import TcpProtoSpec.SendStream.Part2

namespace TcpProtoSpec.SendStream

open TcpProtoSpec

section Log

variable {a : Agreed} {net : Network} {cfg : LocalConfig}

/-- An arriving segment moves SND.UNA forward over sent sequence space only
(§3.10.7.4: "If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <- SEG.ACK"),
and the queue keeps only octets of segments not wholly acknowledged. -/
theorem hasIss_received {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat} {r : Rx}
    (hi : HasIss V a p s N U) (hiss : (sndState a p).iss = some s) (hsh : sndShiftNow a p ≤ maxShift) :
    ∃ U', HasIss V a (p ++ [.received r]) s N U' := by
  have hfs : ourFinSeq (p ++ [.received r]) = ourFinSeq p := ourFinSeq_notSent _ _ rfl
  have hF : (ourFinSeq p).isSome.toNat ≤ 1 := by cases (ourFinSeq p).isSome <;> decide
  have hspan := hi.span
  have huLe := hi.uLe
  have hstnxt : (sndState a (p ++ [.received r])).nxt = (sndState a p).nxt := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp only; split_ifs <;> rfl
  have hstwnd : ∀ w, (sndState a (p ++ [.received r])).wnd = some w → w.2.2 ≤ 65535 * 2 ^ 14 := by
    intro w hw
    have hor : (sndState a (p ++ [.received r])).wnd = (sndState a p).wnd ∨
        (sndState a (p ++ [.received r])).wnd =
          some (r.seg.header.seq, r.seg.header.ack, peerWindow r.seg (sndShiftNow a p)) ∨
        (sndState a (p ++ [.received r])).wnd =
          some (r.seg.header.seq, r.seg.header.ack, peerWindow r.seg 0) := by
      rw [ZeroWindow.sndState_append]; unfold sndStep; simp only
      split_ifs <;> simp
    rcases hor with h | h | h
    · rw [h] at hw; exact hi.wnd w hw
    · rw [h] at hw
      rw [← Option.some.inj hw]
      exact peerWindow_le r.seg hsh
    · rw [h] at hw
      rw [← Option.some.inj hw]
      exact peerWindow_le r.seg (Nat.zero_le maxShift)
  by_cases hc : (r.d.action == .process && r.seg.header.flags.ack && (sndState a p).iss.isSome) = true
  · have huna' : (sndState a (p ++ [.received r])).una =
        if (lt32 (sndState a p).una r.seg.header.ack && le32 r.seg.header.ack (sndState a p).nxt) = true
        then r.seg.header.ack else (sndState a p).una := by
      rw [ZeroWindow.sndState_append]; unfold sndStep; simp only [hc, ↓reduceIte]
    have hsa' : (sndState a (p ++ [.received r])).synAcked = ((sndState a p).synAcked ||
        ((sndState a p).iss == some (sndState a p).una &&
          (lt32 (sndState a p).una r.seg.header.ack && le32 r.seg.header.ack (sndState a p).nxt))) := by
      rw [ZeroWindow.sndState_append]; unfold sndStep; simp only [hc, ↓reduceIte]
    by_cases hadv : (lt32 (sndState a p).una r.seg.header.ack && le32 r.seg.header.ack (sndState a p).nxt) = true
    · simp only [Bool.and_eq_true] at hadv
      obtain ⟨hlt, hle⟩ := hadv
      have hak := pos_of (sndState a p).una r.seg.header.ack
      generalize hd : (r.seg.header.ack - (sndState a p).una).toNat = d at hak
      rw [hi.una, pos_add] at hak
      have hdlt : 0 < d ∧ d < 2 ^ 31 := by
        rw [lt32_toNat, hd] at hlt; simpa using hlt
      have hdK : U + d ≤ 1 + N + (ourFinSeq p).isSome.toNat := by
        by_contra hcon
        rw [hak, hi.nxt, le32_pos_rev s (by omega) (by omega)] at hle
        cases hle
      have hadv' : (lt32 (sndState a p).una r.seg.header.ack && le32 r.seg.header.ack (sndState a p).nxt) = true := by
        simp [hlt, hle]
      have huna2 : (sndState a (p ++ [.received r])).una = s + UInt32.ofNat (U + d) := by
        rw [huna', hadv', hak]; rfl
      refine ⟨U + d, ?_, ?_, huna2, ?_, by omega, ?_, ?_, hstwnd⟩
      · rw [hstnxt, hfs]; exact hi.nxt
      · rw [hfs]; exact hi.fin
      · rw [hfs]; exact hdK
      · intro hf
        exfalso
        rw [hsa'] at hf
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hf
        obtain ⟨hf1, hf2⟩ := hf
        have hU0 := hi.uZero hf1
        rcases hf2 with hf2 | hf2
        · rw [hiss, hi.una, hU0] at hf2; simp at hf2
        · rcases hf2 with hf2 | hf2
          · rw [hlt] at hf2; cases hf2
          · rw [hle] at hf2; cases hf2
      · intro h' hh'
        rw [sentOctets_received, huna2, hi.una, lt32_pos s (by omega) (by omega)] at hh'
        simp only [show U < U + d by omega, decide_true, ↓reduceIte, List.mem_filter] at hh'
        obtain ⟨hO, hkeep⟩ := hh'
        obtain ⟨m, kU, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hi.octets h' hO
        refine ⟨m, kU, h1, h2, h3, h4, h5, ?_, h7, h8⟩
        by_contra hcon
        rw [h3, le32_pos s (by omega) (by omega)] at hkeep
        cases hkeep
    · have hU : (sndState a (p ++ [.received r])).una = (sndState a p).una := by
        rw [huna']; simp [hadv]
      refine ⟨U, ?_, ?_, by rw [hU]; exact hi.una, by rw [hfs]; exact huLe, hspan, ?_, ?_, hstwnd⟩
      · rw [hstnxt, hfs]; exact hi.nxt
      · rw [hfs]; exact hi.fin
      · intro hf
        rw [hsa'] at hf
        simp only [Bool.or_eq_false_iff] at hf
        exact hi.uZero hf.1
      · intro h' hh'
        rw [sentOctets_received, hU, lt32_self] at hh'
        exact hi.octets h' hh'
  · have huna : (sndState a (p ++ [.received r])).una = (sndState a p).una := by
      rw [ZeroWindow.sndState_append]; unfold sndStep; simp only [hc, Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    have hsa : (sndState a (p ++ [.received r])).synAcked = (sndState a p).synAcked := by
      rw [ZeroWindow.sndState_append]; unfold sndStep; simp only [hc, Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    refine ⟨U, ?_, ?_, by rw [huna]; exact hi.una, by rw [hfs]; exact huLe, hspan,
      by rw [hsa]; exact hi.uZero, ?_, hstwnd⟩
    · rw [hstnxt, hfs]; exact hi.nxt
    · rw [hfs]; exact hi.fin
    · intro h' hh'
      rw [sentOctets_received, huna, lt32_self] at hh'
      exact hi.octets h' hh'

/-- Entries that are not segments change none of it. -/
theorem hasIss_other {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat} {e : Event}
    (hi : HasIss V a p s N U) (he1 : e.tx? = none) (he2 : e.rx? = none) :
    HasIss V a (p ++ [e]) s N U := by
  have hst : sndState a (p ++ [e]) = sndState a p := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; cases e <;> simp_all [Event.tx?, Event.rx?]
  have hfs : ourFinSeq (p ++ [e]) = ourFinSeq p := ourFinSeq_notSent _ _ he1
  have hO : sentOctets a (p ++ [e]) = sentOctets a p := sentOctets_other _ _ _ he1 he2
  exact ⟨by rw [hst, hfs]; exact hi.nxt, by rw [hfs]; exact hi.fin, by rw [hst]; exact hi.una,
    by rw [hfs]; exact hi.uLe, hi.span, by rw [hst]; exact hi.uZero, by rw [hO]; exact hi.octets,
    by rw [hst]; exact hi.wnd⟩

/-- The first SYN chooses ISS = SEG.SEQ, with SND.UNA = ISS and SND.NXT
just past the SYN and its data (§3.10.1: "Set SND.UNA to ISS, SND.NXT to
ISS+1"); its data octets are the first of the stream. -/
theorem hasIss_first {V : Nat → UInt8 → Prop} {p : List Event} {x : Tx}
    (hn : NoIss a p) (hiss0 : (sndState a p).iss = none) (hok : SendOk net cfg a p x)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hV : ∀ i < x.seg.data.length, sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
      V (0 + newIndex a p x.seg i) (x.seg.data.getD i 0)) :
    (sndState a (p ++ [.sent x])).iss = some x.seg.header.seq ∧
      HasIss V a (p ++ [.sent x]) x.seg.header.seq (newOctets a p x.seg) 0 := by
  have hrules := hok.2.1
  have hlen := data_le hok
  have hka : keepAliveForm (sndState a p) x.seg = false := by simp [keepAliveForm, hn.synAcked]
  have hfin : x.seg.header.flags.fin = false := by
    have h := hrules.1
    unfold SendSequenceOk at h
    simp only [hka, Bool.false_eq_true, ↓reduceIte] at h
    exact (h hrst).1 hsyn
  have hst : sndState a (p ++ [.sent x]) = sndStep a (sndState a p) (p, .sent x) :=
    ZeroWindow.sndState_append a p _
  have hiss' : (sndState a (p ++ [.sent x])).iss = some x.seg.header.seq := by
    rw [hst]; unfold sndStep; simp [hrst, hka, hiss0, Segment.isSyn, hsyn]
  have hnxt' : (sndState a (p ++ [.sent x])).nxt = x.seg.header.seq + UInt32.ofNat x.seg.segLen := by
    rw [hst]; unfold sndStep; simp [hrst, hka, hiss0, Segment.isSyn, hsyn]
  have huna' : (sndState a (p ++ [.sent x])).una = x.seg.header.seq := by
    rw [hst]; unfold sndStep; simp [hrst, hka, hiss0, Segment.isSyn, hsyn]
  have hwnd' : (sndState a (p ++ [.sent x])).wnd = none := by
    rw [hst]; unfold sndStep; simp [hrst, hka, hiss0, Segment.isSyn, hsyn, hn.wnd]
  have hss : streamSend a p x.seg = true := by simp [streamSend, hrst, hka]
  have hsb : ∀ y, sentBefore a p y = false := by intro y; simp [sentBefore, hn.octets]
  have hP : ∀ i < x.seg.data.length, (!sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i)) = decide (0 ≤ i) := by
    intro i _; simp [hsb]
  have hnewc : newOctets a p x.seg = x.seg.data.length := by
    unfold newOctets
    simp only [hss, ↓reduceIte]
    rw [count_new hP _ (Nat.le_refl _)]; rfl
  have hidx : ∀ i ≤ x.seg.data.length, newIndex a p x.seg i = i := fun i hi => by
    unfold newIndex; rw [count_new hP i hi]; rfl
  have hfs : ourFinSeq (p ++ [.sent x]) = none := by
    rw [ourFinSeq_append, hn.fin]; simp [hfin]
  have hbase : x.seg.firstDataSeq = x.seg.header.seq + UInt32.ofNat 1 := by
    simp [Segment.firstDataSeq, hsyn]
  refine ⟨hiss', ?_⟩
  rw [hnewc]
  refine ⟨?_, (by rw [hfs]; intro f hf; cases hf), (by rw [huna']; simp), by omega, by omega, fun _ => rfl,
    ?_, ?_⟩
  · rw [hnxt', hfs]
    simp only [Segment.segLen, hsyn, hfin, ↓reduceIte, Bool.false_eq_true, Option.isSome_none,
      Bool.toNat_false, Nat.add_zero]
    congr 2; omega
  · intro h' hh'
    rw [sentOctets_sent] at hh'
    simp only [hrst, hka, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hn.octets] at hh'
    rcases (octetStep_fold x _ [] x.seg.data.length).2 h' hh' with ⟨h, hO, -⟩ | ⟨i, hi, hs, hv, hk, -⟩
    · cases hO
    · have hVi := hV i hi (hsb _)
      rw [hidx i (by omega), Nat.zero_add] at hVi
      refine ⟨i, 1 + x.seg.data.length, by rw [hs, hbase, pos_add], hi, by rw [hk, hbase, pos_add],
        by omega, by omega, by omega, by omega, by rw [hv]; exact hVi⟩
  · intro w hw
    rw [hwnd'] at hw
    cases hw

end Log

section WndNone

/-- Once SND.WND is set, no event clears it. -/
theorem sndStep_wnd_isSome (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : st.wnd.isSome = true) : (sndStep a st pe).wnd.isSome = true := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact h
      | some _ => exact h
  | received r =>
    dsimp only
    by_cases h1 : r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome
    · simp only [h1, ↓reduceIte]
      split_ifs
      · rfl
      · exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact h

/-- One event with no window set before or after it keeps our SYN
unacknowledged: an ACK that advances SND.UNA lies in (SND.UNA, SND.NXT] and,
with our SYN unacknowledged, passes the update test, so it sets the window. -/
private theorem sndStep_wnd_none_step (a : Agreed) (st : SndState) (pre : List Event)
    (e : Event) (hw : st.wnd = none) (hsa : st.synAcked = false)
    (h' : (sndStep a st (pre, e)).wnd = none) :
    (sndStep a st (pre, e)).synAcked = false := by
  cases e with
  | sent x =>
    unfold sndStep
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact hsa
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact hsa
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hsa
      | some _ => exact hsa
  | received r =>
    unfold sndStep at h' ⊢
    dsimp only at h' ⊢
    by_cases h1 : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
    · simp only [h1, ↓reduceIte] at h' ⊢
      by_cases hadv : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true
      · exfalso
        have hb := Bool.and_eq_true _ _ |>.mp hadv
        have hle : le32 st.una r.seg.header.ack = true := by
          unfold le32; rw [hb.1, Bool.or_true]
        simp [hsa, hw, hle, hb.1, hb.2] at h'
      · have hadv' : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
          simpa using hadv
        simp [hsa, hadv']
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h' ⊢
      by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome &&
          st.wnd.isNone) = true
      · simp [h2] at h'
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hsa
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact hsa

/-- **Until SND.WND is set, our SYN is not acknowledged** (RFC 9293 section
3.10.7.4, fifth check): only a processed ACK in (SND.UNA, SND.NXT]
acknowledges our SYN, and with our SYN unacknowledged such an ACK passes the
window update test, so it sets SND.WND. -/
theorem synAcked_false_of_wnd_none (a : Agreed) :
    ∀ p : List Event, (sndState a p).wnd = none → (sndState a p).synAcked = false := by
  refine snoc_induct (fun _ => rfl) ?_
  intro pre ev ih hw'
  rw [ZeroWindow.sndState_append] at hw' ⊢
  have hw : (sndState a pre).wnd = none := by
    cases h : (sndState a pre).wnd with
    | none => rfl
    | some _ =>
      have hs := sndStep_wnd_isSome a (sndState a pre) (pre, ev) (by simp [h])
      simp [hw'] at hs
  exact sndStep_wnd_none_step a _ pre ev hw (ih hw) hw'

end WndNone

/-! ## The outstanding span

Along every log whose entries meet `EventOk`, SND.NXT - SND.UNA is at most
the largest scaled peer window, 65535 · 2^14, plus one position for an
initial SYN or a zero-window probe and one for the FIN
(`sndFlight_le_window_max_of_eventOk`), so below 2^31
(`sndFlight_lt_half_of_eventOk`). Every retained octet of the retransmission
queue keeps its `keepUntil` within 65535 of its own sequence number and
within that span past SND.UNA (`sentOctets_held_of_eventOk`). -/

section Outstanding

theorem u32_sub_toNat (a b : UInt32) :
    (a - b).toNat = (a.toNat + 4294967296 - b.toNat) % 4294967296 := by
  have ha : a.toBitVec.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toBitVec.toNat < 4294967296 := b.toBitVec.isLt
  change (a.toBitVec - b.toBitVec).toNat = (a.toBitVec.toNat + 4294967296 - b.toBitVec.toNat) % 4294967296
  rw [BitVec.toNat_sub]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]; omega

theorem u32_add_toNat (a b : UInt32) :
    (a + b).toNat = (a.toNat + b.toNat) % 4294967296 := by
  change (a.toBitVec + b.toBitVec).toNat = (a.toBitVec.toNat + b.toBitVec.toNat) % 4294967296
  rw [BitVec.toNat_add]

theorem u32_ofNat_toNat (n : Nat) :
    (UInt32.ofNat n).toNat = n % 4294967296 := by
  change (BitVec.ofNat 32 n).toNat = n % 4294967296
  rw [BitVec.toNat_ofNat]

theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

namespace PrivateHelpers
theorem u32_add_assoc (a b c : UInt32) : a + b + c = a + (b + c) := by
  apply u32_eq_of_toNat_eq
  rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_add_toNat]
  omega
end PrivateHelpers
open PrivateHelpers

namespace PrivateHelpers
theorem u32_add_sub_assoc (a b c : UInt32) : a + b - c = (a - c) + b := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat, u32_add_toNat, u32_sub_toNat]
  omega
end PrivateHelpers

namespace PrivateHelpers
theorem u32_add_sub_add_right (a b c : UInt32) : (a + c) - (b + c) = a - b := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat, u32_add_toNat, u32_sub_toNat]
  omega
end PrivateHelpers

namespace PrivateHelpers
theorem u32_add_zero (a : UInt32) : a + 0 = a := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  rw [u32_add_toNat]; show (a.toNat + 0) % 4294967296 = a.toNat; omega
end PrivateHelpers

theorem u32_ofNat_sub_ofNat {a b : Nat} (hle : a ≤ b) (hlt : b - a < 4294967296) :
    (UInt32.ofNat b - UInt32.ofNat a).toNat = b - a := by
  rw [u32_sub_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
  have hq1 : a = 4294967296 * (a / 4294967296) + a % 4294967296 := (Nat.div_add_mod a 4294967296).symm
  have hq2 : b = 4294967296 * (b / 4294967296) + b % 4294967296 := (Nat.div_add_mod b 4294967296).symm
  have hm1 : a % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hm2 : b % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have h2 : (b % 4294967296 + 4294967296 - a % 4294967296) % 4294967296 = (b - a) % 4294967296 := by omega
  rw [h2, Nat.mod_eq_of_lt hlt]

theorem u32_add_sub_cancel_left (a b : UInt32) :
    (a + b - a).toNat = b.toNat := by
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat]
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  omega

theorem u32_sub_add_split (a b c : UInt32) :
    (c - a).toNat = ((c - b).toNat + (b - a).toNat) % 4294967296 := by
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_sub_toNat, u32_sub_toNat]
  omega

theorem lt32_iff (a b : UInt32) :
    lt32 a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2147483648 := by
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hsub := u32_sub_toNat b a
  have hva : SerialArithmetic.Valid 32 a.toNat := ⟨by omega, by unfold SerialArithmetic.modulus; omega⟩
  have hvb : SerialArithmetic.Valid 32 b.toNat := ⟨by omega, by unfold SerialArithmetic.modulus; omega⟩
  have hhf : SerialArithmetic.half 32 = 2147483648 := by
    unfold SerialArithmetic.half SerialArithmetic.modulus; decide
  simp only [lt32, SerialArithmetic.classify, SerialArithmetic.tcpBits, hva, hvb, and_self,
    ↓reduceIte, hhf, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega

theorem le32_iff (a b : UInt32) :
    le32 a b = true ↔ (b - a).toNat < 2147483648 := by
  unfold le32
  simp only [Bool.or_eq_true, beq_iff_eq, lt32_iff]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · simp
    · exact h
  · intro h
    by_cases h0 : (b - a).toNat = 0
    · left
      have ha : a.toNat < 4294967296 := a.toBitVec.isLt
      have hb : b.toNat < 4294967296 := b.toBitVec.isLt
      rw [u32_sub_toNat] at h0
      exact u32_eq_of_toNat_eq (by omega)
    · right; exact ⟨by omega, h⟩

theorem peerWindow_le_of_shift_le (seg : Segment) (shift : Nat) (hsh : shift ≤ 14) :
    peerWindow seg shift ≤ 1073725440 := by
  unfold peerWindow
  have hw : seg.header.window.toNat ≤ 65535 := by
    have := seg.header.window.toBitVec.isLt; simp at this; omega
  have hp : 2 ^ shift ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
  have h1 : seg.header.window.toNat * 2 ^ shift ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hw hp
  have h14 : 65535 * 2 ^ 14 = 1073725440 := by decide
  split <;> omega

namespace PrivateHelpers
theorem sentOctets_snoc (a : Agreed) (p : List Event) (e : Event) :
    sentOctets a (p ++ [e]) =
      match e with
      | .sent t =>
        if t.seg.header.flags.rst || keepAliveForm (sndState a p) t.seg then sentOctets a p else
        let inside := match peerAckWindow a p with
          | none => false
          | some (ak, w) => (List.range t.seg.data.length).all
              (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))
        (List.range t.seg.data.length).foldl (fun hs i =>
          let y := t.seg.firstDataSeq + UInt32.ofNat i
          let ed := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
          if hs.any (fun h => h.seq == y) then
            hs.map (fun h => if h.seq == y then
              { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil ed then ed else h.keepUntil }
              else h)
          else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                        count := 1, originalInWindow := inside, keepUntil := ed }]) (sentOctets a p)
      | .received _ =>
        let before := sndState a p
        let after := sndState a (p ++ [e])
        if lt32 before.una after.una then
          (sentOctets a p).filter (fun h => !le32 h.keepUntil after.una)
        else sentOctets a p
      | _ => sentOctets a p := by
  unfold sentOctets
  rw [Progress.withPrefix_append, List.foldl_append]
  rfl
end PrivateHelpers

namespace PrivateHelpers
/-- Inductive invariant on `(sndState a p, sentOctets a p)` over any trace `p`
whose events all satisfy `EventOk`. -/
def SndOctetsInv (a : Agreed) (p : List Event) : Prop :=
  let st := sndState a p
  (st.iss = none →
    sentOctets a p = [] ∧ st.synAcked = false ∧ st.wnd = none ∧ ourFinSeq p = none ∧
    ourSyns p = [] ∧
    (ended p = false → pendingAbort a p = false →
      ((peerSyn p).isSome = false ∧ ∀ q ∈ owedReplies a p, ∃ o, q = .rst o) ∨
      (awaitingRstClose p = true ∧ ∃ o, owedReplies a p = [.rst o]) ∨
      ∃ rsts tail, (∀ q ∈ rsts, ∃ o, q = .rst o) ∧ owedReplies a p = rsts ++ .synAck :: tail)) ∧
  (∀ iss, st.iss = some iss →
    (st.synAcked = false → st.una = iss ∧ 1 ≤ (st.nxt - st.una).toNat) ∧
    (st.wnd = none → st.una = iss)) ∧
  (st.synAcked = true → (peerSyn p).isSome = true) ∧
  (∀ f, ourFinSeq p = some f → st.iss.isSome = true ∧ st.nxt = f + 1 ∧ (peerSyn p).isSome = true) ∧
  (∀ w1 w2 w, st.wnd = some (w1, w2, w) → w ≤ 1073725440) ∧
  (st.iss.isSome = true →
    (st.nxt - st.una).toNat ≤ 1073725441 + (if (ourFinSeq p).isSome then 1 else 0) ∧
    ∀ h ∈ sentOctets a p,
      1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
      1 ≤ (h.keepUntil - st.una).toNat ∧ (h.keepUntil - st.una).toNat ≤ (st.nxt - st.una).toNat)
end PrivateHelpers

namespace PrivateHelpers
theorem owedReplies_snoc (a : Agreed) (p : List Event) (e : Event) :
    owedReplies a (p ++ [e]) = owedStep a (owedReplies a p) (p, e) := by
  unfold owedReplies
  rw [Progress.withPrefix_append, List.foldl_append]; rfl
end PrivateHelpers

namespace PrivateHelpers
theorem ended_snoc (p : List Event) (e : Event) :
    ended (p ++ [e]) = (ended p || match e with
      | .closed _ _ => true
      | .received r => r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen
      | .sent _ => awaitingRstClose p
      | _ => false) := by
  unfold ended
  rw [Progress.withPrefix_append, List.any_append]
  cases e <;> simp
end PrivateHelpers

private theorem pendingAbort_snoc_nonSent (a : Agreed) (p : List Event) (e : Event)
    (hns : ∀ t, e ≠ .sent t) :
    pendingAbort a (p ++ [e]) = false := by
  unfold pendingAbort
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  simp only [List.getLast?_singleton]
  cases e with
  | sent t => exact False.elim (hns t rfl)
  | _ => rfl

theorem isSyn_of_process_of_peerSyn_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {pre : List Event} {r : Rx}
    (hev_ok : EventOk net cfg a (pre, .received r))
    (hps0 : ¬ (peerSyn pre).isSome = true)
    (hact : r.d.action = .process) :
    r.seg.isSyn = true := by
  have hro := hev_ok.2.2.2.2.2.2
  have hdis : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = false := by
    have h1 := hro.2.2.2.2.2.2.2.1
    by_cases hd : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
    · simp only [hd, ↓reduceIte] at h1; rw [hact] at h1; cases h1
    · exact Bool.eq_false_iff.mpr hd
  have hao := hro.2.2.2.2.2.2.2.1
  simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hao
  unfold ActionOk at hao
  have hph_not_sync : phase a pre = .start ∨ phase a pre = .synSent := by
    unfold phase established
    have hpsf : (peerSyn pre).isSome = false := Bool.eq_false_iff.mpr hps0
    simp only [hpsf, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hph_not_sync with hph0 | hph0
  · rw [hph0] at hao
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hao
    by_cases ha : r.seg.header.flags.ack = true
    · simp only [ha, ↓reduceIte] at hao
      cases hrf : r.seg.header.flags.rst <;> (simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hao; rw [hact] at hao; cases hao)
    · simp only [ha] at hao
      by_cases hrf : r.seg.header.flags.rst = true
      · simp only [hrf, ↓reduceIte] at hao; rw [hact] at hao; cases hao
      · simp only [hrf] at hao
        by_cases hsy : r.seg.header.flags.syn = true
        · exact hsy
        · simp only [hsy] at hao; rw [hact] at hao; cases hao
  · rw [hph0] at hao
    simp only [show (Phase.synSent != Phase.start) = true from rfl, Bool.true_and] at hao
    split at hao
    · rw [hact] at hao; cases hao
    · split at hao
      · rw [hact] at hao; split at hao <;> cases hao
      · split at hao
        · rw [hact] at hao; split at hao <;> cases hao
        · split at hao
          · rw [hact] at hao; split at hao <;> cases hao
          · split at hao
            · rename_i hsy; exact hsy
            · rw [hact] at hao; cases hao

end Outstanding

end TcpProtoSpec.SendStream
