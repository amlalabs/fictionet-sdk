import TcpProtoSpec.Endpoint
import TcpSerialEquivalence

/-! # TcpLayerTopRowRecoveryKarnOnce: a retransmission is not sent once (RFC 6298 section 3)

Karn's algorithm takes no RTT sample from a segment that was retransmitted. In the spec a send
is `sentOnce` when no other stream send occupied one of its positions while that position stayed
outstanding. This module shows from the valid trace alone that a send occupying a position that
is outstanding before it is not sent once (`not_sentOnce_of_outstanding`).

The argument: a position becomes outstanding only through a stream send that occupies it
(`new_outstanding`): SND.NXT grows only by sends, and a send that grows it starts at or below the
old SND.NXT (RFC 9293 section 3.4: non-SYN sends have `SEG.SEQ =< SND.NXT`, `SendRules`), or is
our SYN, at the ISS with SND.UNA there or before any peer SYN with the whole flight within one
SYN of the ISS (`PeerFree`). So every outstanding position has a stream send that occupies it
and after which it stayed outstanding (`outstanding_witness`), and that send is the other
transmission `sentOnce` rules out. -/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowRecoveryKarnOnce

/-! ## 32-bit arithmetic -/

theorem u32_sub_val (a b : UInt32) :
    (a - b).toNat = (4294967296 - b.toNat + a.toNat) % 4294967296 := by
  change (a.toBitVec - b.toBitVec).toNat = _
  rw [BitVec.toNat_sub]
  rfl

theorem u32_add_val (a b : UInt32) :
    (a + b).toNat = (a.toNat + b.toNat) % 4294967296 := by
  change (a.toBitVec + b.toBitVec).toNat = _
  rw [BitVec.toNat_add]
  rfl

theorem u32_ofNat_val (n : Nat) (h : n < 4294967296) : (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt' (by simpa using h)

theorem lt32_iff (a b : UInt32) :
    lt32 a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2147483648 := by
  rw [← SerialEquivalence.lt32_eq]
  simp [Before.lt32]

theorem le32_iff (a b : UInt32) :
    le32 a b = true ↔ (b - a).toNat < 2147483648 := by
  rw [← SerialEquivalence.le32_eq]
  simp only [Before.le32, Before.lt32, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · simp
    · exact h
  · intro h
    by_cases heq : a = b
    · exact Or.inl heq
    · refine Or.inr ⟨?_, h⟩
      by_contra h0
      apply heq
      have hsub := u32_sub_val b a
      have ha := a.toNat_lt; have hb := b.toNat_lt
      have hnat : a.toNat = b.toNat := by omega
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)

theorem inRange32_iff (lo : UInt32) (n : Nat) (x : UInt32) :
    inRange32 lo n x = true ↔ (x - lo).toNat < n := by
  rw [← SerialEquivalence.inRange32_eq]
  simp [Before.inRange32]

theorem outstanding_iff (st : SndState) (y : UInt32) :
    outstanding st y = true ↔
      st.iss.isSome = true ∧ (y - st.una).toNat < (st.nxt - st.una).toNat := by
  simp [outstanding, inRange32_iff]

theorem occupies_iff (s : Segment) (y : UInt32) :
    occupies s y = true ↔ (y - s.header.seq).toNat < s.segLen := by
  simp [occupies, inRange32_iff]

/-! ## Sequence arithmetic on the unwrapped values -/

theorem dist_or (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    ((4294967296 - a + b) % 4294967296 = b - a ∧ a ≤ b) ∨
      ((4294967296 - a + b) % 4294967296 = 4294967296 - a + b ∧ b < a) := by
  omega

theorem add_or (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    ((a + b) % 4294967296 = a + b ∧ a + b < 4294967296) ∨
      ((a + b) % 4294967296 = a + b - 4294967296 ∧ 4294967296 ≤ a + b) := by
  omega

theorem core_new_syn (s y L : Nat) (hs : s < 4294967296) (hy : y < 4294967296)
    (hL : L < 2147483648)
    (hnew : (4294967296 - s + y) % 4294967296 <
      (4294967296 - s + (s + L) % 4294967296) % 4294967296) :
    (4294967296 - s + y) % 4294967296 < L := by
  have e1 := add_or s L hs (by omega)
  generalize (s + L) % 4294967296 = e at *
  have d1 := dist_or s y hs hy
  have d2 := dist_or s e hs (by omega)
  generalize (4294967296 - s + y) % 4294967296 = x1 at *
  generalize (4294967296 - s + e) % 4294967296 = x2 at *
  omega

theorem core_peer_init (s L : Nat) (hs : s < 4294967296) (hL : L < 2147483648) :
    (4294967296 - s + s) % 4294967296 ≤ (4294967296 - s + (s + L) % 4294967296) % 4294967296 ∧
      (4294967296 - s + (s + L) % 4294967296) % 4294967296 < 2147483648 := by
  have e1 := add_or s L hs (by omega)
  generalize (s + L) % 4294967296 = e at *
  have d1 := dist_or s s hs hs
  have d2 := dist_or s e hs (by omega)
  generalize (4294967296 - s + s) % 4294967296 = x1 at *
  generalize (4294967296 - s + e) % 4294967296 = x2 at *
  omega

theorem core_peer_syn (u n i L : Nat) (hu : u < 4294967296) (hn : n < 4294967296)
    (hi : i < 4294967296) (hL : L < 2147483648)
    (h1 : (4294967296 - i + u) % 4294967296 ≤ (4294967296 - i + n) % 4294967296)
    (h2 : (4294967296 - i + n) % 4294967296 < 2147483648)
    (l1 : 0 < (4294967296 - n + (i + L) % 4294967296) % 4294967296)
    (l2 : (4294967296 - n + (i + L) % 4294967296) % 4294967296 < 2147483648) :
    (4294967296 - i + u) % 4294967296 ≤ (4294967296 - i + (i + L) % 4294967296) % 4294967296 ∧
      (4294967296 - i + (i + L) % 4294967296) % 4294967296 < 2147483648 := by
  have e1 := add_or i L hi (by omega)
  generalize (i + L) % 4294967296 = e at *
  have d1 := dist_or i u hi hu
  have d2 := dist_or i n hi hn
  have d3 := dist_or n e hn (by omega)
  have d4 := dist_or i e hi (by omega)
  generalize (4294967296 - i + u) % 4294967296 = x1 at *
  generalize (4294967296 - i + n) % 4294967296 = x2 at *
  generalize (4294967296 - n + e) % 4294967296 = x3 at *
  generalize (4294967296 - i + e) % 4294967296 = x4 at *
  omega

theorem core_peer_recv (u n i a : Nat) (hu : u < 4294967296) (hn : n < 4294967296)
    (hi : i < 4294967296) (ha : a < 4294967296)
    (h1 : (4294967296 - i + u) % 4294967296 ≤ (4294967296 - i + n) % 4294967296)
    (h2 : (4294967296 - i + n) % 4294967296 < 2147483648)
    (a1 : 0 < (4294967296 - u + a) % 4294967296)
    (a2 : (4294967296 - u + a) % 4294967296 < 2147483648)
    (b : (4294967296 - a + n) % 4294967296 < 2147483648) :
    (4294967296 - i + a) % 4294967296 ≤ (4294967296 - i + n) % 4294967296 ∧
      (4294967296 - i + n) % 4294967296 < 2147483648 := by
  have d1 := dist_or i u hi hu
  have d2 := dist_or i n hi hn
  have d3 := dist_or u a hu ha
  have d4 := dist_or a n ha hn
  have d5 := dist_or i a hi ha
  generalize (4294967296 - i + u) % 4294967296 = x1 at *
  generalize (4294967296 - i + n) % 4294967296 = x2 at *
  generalize (4294967296 - u + a) % 4294967296 = x3 at *
  generalize (4294967296 - a + n) % 4294967296 = x4 at *
  generalize (4294967296 - i + a) % 4294967296 = x5 at *
  omega

theorem core_new_free (u n i y L : Nat) (hu : u < 4294967296) (hn : n < 4294967296)
    (hi : i < 4294967296) (hy : y < 4294967296) (hL : L < 2147483648)
    (h1 : (4294967296 - i + u) % 4294967296 ≤ (4294967296 - i + n) % 4294967296)
    (h2 : (4294967296 - i + n) % 4294967296 < 2147483648)
    (l1 : 0 < (4294967296 - n + (i + L) % 4294967296) % 4294967296)
    (l2 : (4294967296 - n + (i + L) % 4294967296) % 4294967296 < 2147483648)
    (hnew : (4294967296 - u + y) % 4294967296 <
      (4294967296 - u + (i + L) % 4294967296) % 4294967296) :
    (4294967296 - i + y) % 4294967296 < L := by
  have e1 := add_or i L hi (by omega)
  generalize (i + L) % 4294967296 = e at *
  have d1 := dist_or i u hi hu
  have d2 := dist_or i n hi hn
  have d3 := dist_or n e hn (by omega)
  have d4 := dist_or u y hu hy
  have d5 := dist_or u e hu (by omega)
  have d6 := dist_or i y hi hy
  generalize (4294967296 - i + u) % 4294967296 = x1 at *
  generalize (4294967296 - i + n) % 4294967296 = x2 at *
  generalize (4294967296 - n + e) % 4294967296 = x3 at *
  generalize (4294967296 - u + y) % 4294967296 = x4 at *
  generalize (4294967296 - u + e) % 4294967296 = x5 at *
  generalize (4294967296 - i + y) % 4294967296 = x6 at *
  omega

theorem core_new_nonsyn (u n s y L : Nat) (hu : u < 4294967296) (hn : n < 4294967296)
    (hs : s < 4294967296) (hy : y < 4294967296) (hL : L < 2147483648)
    (hle : (4294967296 - s + n) % 4294967296 < 2147483648)
    (l1 : 0 < (4294967296 - n + (s + L) % 4294967296) % 4294967296)
    (l2 : (4294967296 - n + (s + L) % 4294967296) % 4294967296 < 2147483648)
    (hold : ¬ (4294967296 - u + y) % 4294967296 < (4294967296 - u + n) % 4294967296)
    (hnew : (4294967296 - u + y) % 4294967296 <
      (4294967296 - u + (s + L) % 4294967296) % 4294967296) :
    (4294967296 - s + y) % 4294967296 < L := by
  have e1 := add_or s L hs (by omega)
  generalize (s + L) % 4294967296 = e at *
  have d1 := dist_or s n hs hn
  have d2 := dist_or n e hn (by omega)
  have d3 := dist_or u y hu hy
  have d4 := dist_or u n hu hn
  have d5 := dist_or u e hu (by omega)
  have d6 := dist_or s y hs hy
  generalize (4294967296 - s + n) % 4294967296 = x1 at *
  generalize (4294967296 - n + e) % 4294967296 = x2 at *
  generalize (4294967296 - u + y) % 4294967296 = x3 at *
  generalize (4294967296 - u + n) % 4294967296 = x4 at *
  generalize (4294967296 - u + e) % 4294967296 = x5 at *
  generalize (4294967296 - s + y) % 4294967296 = x6 at *
  omega

theorem core_recv_out (u n a y : Nat) (hu : u < 4294967296) (hn : n < 4294967296)
    (ha : a < 4294967296) (hy : y < 4294967296)
    (a1 : 0 < (4294967296 - u + a) % 4294967296)
    (a2 : (4294967296 - u + a) % 4294967296 < 2147483648)
    (b : (4294967296 - a + n) % 4294967296 < 2147483648)
    (hold : ¬ (4294967296 - u + y) % 4294967296 < (4294967296 - u + n) % 4294967296)
    (hnew : (4294967296 - a + y) % 4294967296 < (4294967296 - a + n) % 4294967296) : False := by
  have d1 := dist_or u a hu ha
  have d2 := dist_or a n ha hn
  have d3 := dist_or u y hu hy
  have d4 := dist_or u n hu hn
  have d5 := dist_or a y ha hy
  generalize (4294967296 - u + a) % 4294967296 = x1 at *
  generalize (4294967296 - a + n) % 4294967296 = x2 at *
  generalize (4294967296 - u + y) % 4294967296 = x3 at *
  generalize (4294967296 - u + n) % 4294967296 = x4 at *
  generalize (4294967296 - a + y) % 4294967296 = x5 at *
  omega

/-! ## Prefixes -/

theorem withPrefixAux_append (acc l r : List Event) :
    withPrefixAux acc (l ++ r) = withPrefixAux acc l ++ withPrefixAux (acc ++ l) r := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]

theorem withPrefix_append (l r : List Event) :
    withPrefix (l ++ r) = withPrefix l ++ withPrefixAux l r := by
  simpa [withPrefix] using withPrefixAux_append [] l r

theorem sndState_snoc (a : Agreed) (l : List Event) (e : Event) :
    sndState a (l ++ [e]) = sndStep a (sndState a l) (l, e) := by
  unfold sndState
  rw [withPrefix_append]
  simp [withPrefixAux]

theorem mem_withPrefix_mid (l r : List Event) (e : Event) :
    (l, e) ∈ withPrefix (l ++ e :: r) := by
  rw [withPrefix_append]
  simp [withPrefixAux]

theorem withPrefix_prefix_sub {l r : List Event} {pe : List Event × Event}
    (h : pe ∈ withPrefix l) : pe ∈ withPrefix (l ++ r) := by
  rw [withPrefix_append]
  exact List.mem_append_left _ h

theorem peerSyn_none_of_snoc {p : List Event} {e : Event}
    (h : peerSyn (p ++ [e]) = none) : peerSyn p = none := by
  unfold peerSyn rxs at *
  rw [List.filterMap_append, List.find?_append] at h
  cases hp : (p.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rfl
  | some r => rw [hp] at h; cases h

/-! ## A sent segment is short -/

theorem encodes_data_len_le {net : Network} {seg : Segment} {bs : Bytes}
    (h : Encodes net seg bs) : seg.data.length ≤ 65535 := by
  have hdec := h.1
  unfold decode at hdec
  by_cases h1 : bs.length < fixedHeaderLen
  · simp [h1] at hdec
  by_cases h2 : maxSegmentLen net < bs.length
  · simp [h1, h2] at hdec
  simp only [h1, h2, ↓reduceIte] at hdec
  by_cases h3 : (parseHeader bs).dataOffset < 5
  · simp [h3] at hdec
  by_cases h4 : bs.length < 4 * (parseHeader bs).dataOffset
  · simp [h3, h4] at hdec
  cases h5 : checksumOk net bs with
  | false => simp [h3, h4, h5] at hdec
  | true =>
    simp only [h3, h4, h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
    cases hpo : parseOptions (optionArea bs) with
    | error _ => rw [hpo] at hdec; cases hdec
    | ok os =>
      rw [hpo] at hdec
      have hseg : seg = { header := parseHeader bs, options := os, data := payload bs } :=
        (Except.ok.inj hdec).symm
      rw [hseg]
      have hmax : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
      have hpl : (payload bs).length ≤ bs.length := by
        unfold payload; rw [List.length_drop]; exact Nat.sub_le _ _
      have boundedPayload : (payload bs).length ≤ 65535 := by omega
      exact boundedPayload

theorem segLen_le_of_encodes {net : Network} {seg : Segment} {bs : Bytes}
    (h : Encodes net seg bs) : seg.segLen ≤ 65537 := by
  have := encodes_data_len_le h
  unfold Segment.segLen
  split <;> split <;> omega

/-! ## Send-state invariants -/

/-- Before our SYN is acknowledged SND.UNA is the ISS. -/
theorem una_iss (a : Agreed) :
    ∀ p : List Event, (sndState a p).synAcked = false →
      ∀ i, (sndState a p).iss = some i → (sndState a p).una = i := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ i hi; simp [sndState, withPrefix, withPrefixAux, SndState.init] at hi
  | append_singleton xs e ih =>
    rw [sndState_snoc]
    set st := sndState a xs
    cases e with
    | sent t =>
      unfold sndStep; dsimp only
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
      · simp only [hskip, ↓reduceIte]; exact ih
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        cases hiss : st.iss with
        | none =>
          by_cases hs : t.seg.isSyn = true
          · intro _ i hi; simp only [hs, ↓reduceIte, Option.some.injEq] at hi ⊢; exact hi
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]; intro _ i hi; rw [hiss] at hi; cases hi
        | some i0 =>
          intro hsa i hi
          simp only at hsa hi ⊢
          exact ih hsa i (hiss ▸ hi)
    | received r =>
      unfold sndStep; dsimp only
      by_cases hcond : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [hcond, ↓reduceIte]
        intro hsa i hi
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hsa
        have h1 := ih hsa.1 i hi
        have hneq : (st.iss == some st.una) = true := by rw [hi, h1]; simp
        have hna : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
          rcases hsa.2 with h | h
          · rw [hneq] at h; cases h
          · exact Bool.and_eq_false_iff.mpr h
        simp only [hna, Bool.false_eq_true, ↓reduceIte]
        exact h1
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome &&
            st.wnd.isNone) = true
        · simp only [h2, ↓reduceIte]; exact ih
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ih
    | _ => exact ih

/-- Before any peer SYN only our SYN can have gone (`synced` needs one), so SND.NXT is within
one SYN of the ISS and SND.UNA at or below it. -/
def PeerFree (st : SndState) : Prop :=
  ∀ i, st.iss = some i →
    (st.una - i).toNat ≤ (st.nxt - i).toNat ∧ (st.nxt - i).toNat < 2147483648

/-- A non-SYN, non-RST send needs a peer SYN. -/
theorem peerSyn_of_synced {a : Agreed} {p : List Event} (h : synced a p = true) :
    peerSyn p ≠ none := by
  intro hn
  have hph : phase a p = .start ∨ phase a p = .synSent := by
    unfold phase established
    simp only [hn, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte]
    split <;> simp
  unfold synced at h
  rcases hph with hph | hph <;> rw [hph] at h <;> cases h

/-- A SYN without ACK goes before any peer SYN (`phase` start or SYN-SENT). -/
theorem peerSyn_none_of_phase {a : Agreed} {p : List Event}
    (h : phase a p = .start ∨ phase a p = .synSent) : peerSyn p = none := by
  cases hp : peerSyn p with
  | none => rfl
  | some r =>
    exfalso
    unfold phase at h
    simp only [hp, Option.isSome_some, Bool.true_and] at h
    rcases h with h | h <;> (split at h <;> cases h)

theorem peerFree (a : Agreed) (net : Network) (cfg : LocalConfig) :
    ∀ q : List Event, (∀ pe ∈ withPrefix q, EventOk net cfg a pe) →
      peerSyn q = none → PeerFree (sndState a q) := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro _ _ i hi
    simp [sndState, withPrefix, withPrefixAux, SndState.init] at hi
  | append_singleton xs e ih =>
    intro hev hpn
    have hev0 : ∀ pe ∈ withPrefix xs, EventOk net cfg a pe :=
      fun pe hpe => hev pe (withPrefix_prefix_sub hpe)
    have hpn0 := peerSyn_none_of_snoc hpn
    have hold := ih hev0 hpn0
    have hok : EventOk net cfg a (xs, e) := hev _ (by simpa using mem_withPrefix_mid xs [] e)
    rw [sndState_snoc]
    set st := sndState a xs with hst
    cases e with
    | sent t =>
      unfold sndStep; dsimp only
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
      · simp only [hskip, ↓reduceIte]; exact hold
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
        have hsend : SendOk net cfg a xs t := hok.2.2.2.2.2.2
        obtain ⟨henc, hrules, -⟩ := hsend
        have hL := segLen_le_of_encodes henc
        unfold SendRules at hrules
        obtain ⟨-, -, -, hsynIss, -, -, hnonSyn, -⟩ := hrules
        simp only [Bool.or_eq_true, not_or] at hskip
        have hrst : t.seg.header.flags.rst = false := by simpa using hskip.1
        cases hiss : st.iss with
        | none =>
          by_cases hs : t.seg.isSyn = true
          · simp only [hs, ↓reduceIte]
            intro i hi
            simp only [Option.some.injEq] at hi
            subst hi
            have hsq := t.seg.header.seq.toNat_lt
            simp only [u32_sub_val, u32_add_val, u32_ofNat_val t.seg.segLen (by omega)]
            exact core_peer_init _ _ hsq (by omega)
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            intro i hi; rw [hiss] at hi; cases hi
        | some i0 =>
          intro i hi
          simp only [Option.some.injEq] at hi
          subst hi
          have hsyn : t.seg.header.flags.syn = true := by
            by_contra hns
            have := (hnonSyn (by simpa using hns) hrst).1
            exact peerSyn_of_synced this hpn0
          have hseq : t.seg.header.seq = i0 := hsynIss hsyn i0 hiss
          obtain ⟨hu, hn⟩ := hold i0 hiss
          simp only
          split
          · rename_i hlt
            rw [lt32_iff] at hlt
            have hi0 := i0.toNat_lt
            have hn0 := st.nxt.toNat_lt
            have hu0 := st.una.toNat_lt
            rw [hseq] at hlt
            simp only [u32_sub_val, u32_add_val, u32_ofNat_val t.seg.segLen (by omega)] at hlt hu hn ⊢
            rw [hseq]
            exact core_peer_syn _ _ _ _ hu0 hn0 hi0 (by omega) hu hn hlt.1 hlt.2
          · exact ⟨hu, hn⟩
    | received r =>
      unfold sndStep; dsimp only
      by_cases hcond : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [hcond, ↓reduceIte]
        intro i hi
        simp only at hi
        obtain ⟨hu, hn⟩ := hold i hi
        simp only
        split
        · rename_i hadv
          simp only [Bool.and_eq_true] at hadv
          obtain ⟨h1, h2⟩ := hadv
          rw [lt32_iff] at h1
          rw [le32_iff] at h2
          have hi0 := i.toNat_lt
          have hn0 := st.nxt.toNat_lt
          have hu0 := st.una.toNat_lt
          have ha0 := r.seg.header.ack.toNat_lt
          simp only [u32_sub_val] at h1 h2 hu hn ⊢
          exact core_peer_recv _ _ _ _ hu0 hn0 hi0 ha0 hu hn h1.1 h1.2 h2
        · exact ⟨hu, hn⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome &&
            st.wnd.isNone) = true
        · simp only [h2, ↓reduceIte]; exact hold
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hold
    | _ => exact hold

/-! ## A position becomes outstanding only by a send that occupies it -/

theorem new_outstanding (a : Agreed) (net : Network) (cfg : LocalConfig)
    (p : List Event) (e : Event) (y : UInt32)
    (hok : EventOk net cfg a (p, e))
    (hfree : peerSyn p = none → PeerFree (sndState a p))
    (hbefore : outstanding (sndState a p) y = false)
    (hafter : outstanding (sndState a (p ++ [e])) y = true) :
    ∃ x, e = .sent x ∧ streamSend a p x.seg = true ∧ occupies x.seg y = true := by
  rw [sndState_snoc] at hafter
  have hJ := una_iss a p
  set st := sndState a p with hst
  cases e with
  | sent t =>
    unfold sndStep at hafter; dsimp only at hafter
    by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
    · simp only [hskip, ↓reduceIte] at hafter; rw [hafter] at hbefore; cases hbefore
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hafter
      simp only [Bool.or_eq_true, not_or] at hskip
      have hka : keepAliveForm st t.seg = false := by simpa using hskip.2
      have hstream : streamSend a p t.seg = true := by
        unfold streamSend
        rw [← hst]
        have hr : t.seg.header.flags.rst = false := by simpa using hskip.1
        simp [hr, hka]
      refine ⟨t, rfl, hstream, ?_⟩
      have hsend : SendOk net cfg a p t := hok.2.2.2.2.2.2
      obtain ⟨henc, hrules, -⟩ := hsend
      have hL := segLen_le_of_encodes henc
      unfold SendRules at hrules
      obtain ⟨-, -, -, hsynIss, hsynNoAck, hsynAck, hnonSyn, -⟩ := hrules
      have hrst : t.seg.header.flags.rst = false := by simpa using hskip.1
      rw [occupies_iff]
      have hy0 := y.toNat_lt
      have hsq := t.seg.header.seq.toNat_lt
      cases hiss : st.iss with
      | none =>
        simp only [hiss] at hafter
        by_cases hs : t.seg.isSyn = true
        · simp only [hs, ↓reduceIte] at hafter
          rw [outstanding_iff] at hafter
          obtain ⟨-, hlt⟩ := hafter
          simp only at hlt
          simp only [u32_sub_val, u32_add_val, u32_ofNat_val t.seg.segLen (by omega)] at hlt
          rw [u32_sub_val]
          exact core_new_syn _ _ _ hsq hy0 (by omega) hlt
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hafter
          rw [hafter] at hbefore; cases hbefore
      | some i0 =>
        simp only [hiss] at hafter
        split at hafter
        · rename_i hlt
          rw [outstanding_iff] at hafter
          obtain ⟨-, hnew⟩ := hafter
          try simp only at hnew
          have hold : ¬ (y - st.una).toNat < (st.nxt - st.una).toNat := by
            intro h
            have := (outstanding_iff st y).mpr ⟨by rw [hiss]; rfl, h⟩
            rw [this] at hbefore; cases hbefore
          rw [lt32_iff] at hlt
          have hn0 := st.nxt.toNat_lt
          have hu0 := st.una.toNat_lt
          by_cases hs : t.seg.header.flags.syn = true
          · have hseq : t.seg.header.seq = i0 := hsynIss hs i0 hiss
            by_cases hack : t.seg.header.flags.ack = true
            · -- our SYN unacknowledged: SND.UNA is the ISS
              have hsa : st.synAcked = false := (hsynAck hs hack).2.1
              have hu : st.una = i0 := hJ hsa i0 hiss
              rw [hu, hseq] at hnew
              rw [hseq]
              simp only [u32_sub_val, u32_add_val, u32_ofNat_val t.seg.segLen (by omega)] at hnew
              rw [u32_sub_val]
              have hi0 := i0.toNat_lt
              exact core_new_syn _ _ _ hi0 hy0 (by omega) hnew
            · -- before any peer SYN
              have hph := hsynNoAck hs (by simpa using hack)
              obtain ⟨hu, hn⟩ := hfree (peerSyn_none_of_phase hph) i0 hiss
              rw [hseq] at hlt hnew
              rw [hseq]
              have hi0 := i0.toNat_lt
              simp only [u32_sub_val, u32_add_val, u32_ofNat_val t.seg.segLen (by omega)] at hlt hnew hu hn ⊢
              exact core_new_free _ _ _ _ _ hu0 hn0 hi0 hy0 (by omega) hu hn hlt.1 hlt.2 hnew
          · -- a non-SYN send starts at or below SND.NXT
            have hle := (hnonSyn (by simpa using hs) hrst).2.2.1
            rw [le32_iff] at hle
            simp only [u32_sub_val, u32_add_val, u32_ofNat_val t.seg.segLen (by omega)] at hle hlt hnew hold ⊢
            exact core_new_nonsyn _ _ _ _ _ hu0 hn0 hsq hy0 (by omega) hle hlt.1 hlt.2 hold hnew
        · exfalso
          rw [outstanding_iff] at hafter
          have := (outstanding_iff st y).mpr ⟨by rw [hiss]; rfl, hafter.2⟩
          rw [this] at hbefore; cases hbefore
  | received r =>
    exfalso
    unfold sndStep at hafter; dsimp only at hafter
    by_cases hcond : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
    · simp only [hcond, ↓reduceIte] at hafter
      rw [outstanding_iff] at hafter
      obtain ⟨hs, hnew⟩ := hafter
      try simp only at hs hnew
      have hold : ¬ (y - st.una).toNat < (st.nxt - st.una).toNat := fun h => by
        have := (outstanding_iff st y).mpr ⟨hs, h⟩
        rw [this] at hbefore; cases hbefore
      split at hnew
      · rename_i hadv
        simp only [Bool.and_eq_true] at hadv
        obtain ⟨h1, h2⟩ := hadv
        rw [lt32_iff] at h1
        rw [le32_iff] at h2
        have hy0 := y.toNat_lt
        have hn0 := st.nxt.toNat_lt
        have hu0 := st.una.toNat_lt
        have ha0 := r.seg.header.ack.toNat_lt
        simp only [u32_sub_val] at h1 h2 hold hnew
        exact core_recv_out _ _ _ _ hu0 hn0 ha0 hy0 h1.1 h1.2 h2 hold hnew
      · exact hold hnew
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hafter
      by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome &&
          st.wnd.isNone) = true
      · simp only [h2, ↓reduceIte] at hafter
        rw [outstanding_iff] at hafter
        have := (outstanding_iff st y).mpr hafter
        rw [this] at hbefore; cases hbefore
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hafter
        rw [hafter] at hbefore; cases hbefore
  | _ =>
    exfalso; unfold sndStep at hafter; dsimp only at hafter
    rw [hafter] at hbefore; cases hbefore

/-! ## Every outstanding position has a send it stayed outstanding after -/

theorem proj_take_succ {M : Type} (tr : List (Entry M)) (n : Nat) (h : n < tr.length) :
    proj (tr.take (n + 1)) = proj (tr.take n) ++ (tr[n].event?).toList := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  unfold proj
  rw [List.filterMap_append]
  cases he : tr[n].event? <;> simp [he]

theorem proj_take_append_drop {M : Type} (tr : List (Entry M)) (n : Nat) :
    proj tr = proj (tr.take n) ++ proj (tr.drop n) := by
  conv_lhs => rw [← List.take_append_drop n tr]
  unfold proj
  rw [List.filterMap_append]

theorem sndState_init_not_outstanding (a : Agreed) (y : UInt32) :
    outstanding (sndState a []) y = false := by
  simp [outstanding, sndState, withPrefix, withPrefixAux, SndState.init]

theorem outstanding_witness {M : Type} (a : Agreed) (net : Network) (cfg : LocalConfig)
    (tr : List (Entry M)) (y : UInt32) (hshape : ShapeOk tr)
    (hev : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) :
    ∀ n, n ≤ tr.length → outstanding (sndState a (proj (tr.take n))) y = true →
      ∃ j z m, j < n ∧ tr[j]? = some (.sent z m) ∧
        streamSend a (proj (tr.take j)) z.seg = true ∧ occupies z.seg y = true ∧
        ∀ l, j < l → l ≤ n → outstanding (sndState a (proj (tr.take l))) y = true := by
  intro n
  induction n with
  | zero =>
    intro _ h
    simp only [List.take_zero] at h
    have : proj ([] : List (Entry M)) = [] := rfl
    rw [this, sndState_init_not_outstanding] at h
    cases h
  | succ n ih =>
    intro hn hout
    have hlt : n < tr.length := by omega
    cases hprev : outstanding (sndState a (proj (tr.take n))) y with
    | true =>
      obtain ⟨j, z, m, hj, hz, hs, ho, hcont⟩ := ih (by omega) hprev
      refine ⟨j, z, m, by omega, hz, hs, ho, fun l h1 h2 => ?_⟩
      by_cases hl : l = n + 1
      · rw [hl]; exact hout
      · exact hcont l h1 (by omega)
    | false =>
      rw [proj_take_succ tr n hlt] at hout
      cases hev_n : tr[n].event? with
      | none =>
        rw [hev_n] at hout
        simp only [Option.toList_none, List.append_nil] at hout
        rw [hout] at hprev; cases hprev
      | some ev =>
        rw [hev_n] at hout
        simp only [Option.toList_some] at hout
        have hpre : proj tr = proj (tr.take n) ++ ev :: proj (tr.drop (n + 1)) := by
          rw [proj_take_append_drop tr (n + 1), proj_take_succ tr n hlt, hev_n]
          simp
        have hok : EventOk net cfg a (proj (tr.take n), ev) := by
          apply hev
          rw [hpre]
          exact mem_withPrefix_mid _ _ _
        have hfree : peerSyn (proj (tr.take n)) = none → PeerFree (sndState a (proj (tr.take n))) :=
          peerFree a net cfg _ (fun pe hpe => hev pe (by
            rw [hpre]; exact withPrefix_prefix_sub hpe))
        obtain ⟨x, rfl, hs, ho⟩ := new_outstanding a net cfg _ ev y hok hfree hprev hout
        -- the entry is the send itself (`ShapeOk`: no wire sends)
        have hmem : tr[n] ∈ tr := List.getElem_mem hlt
        have hsh := hshape _ hmem
        obtain ⟨m, hentry⟩ : ∃ m, tr[n] = .sent x m := by
          revert hev_n hsh
          cases tr[n] with
          | wire e =>
            intro hev_n hsh
            simp only [Entry.event?, Option.some.injEq] at hev_n
            subst hev_n
            exact absurd hsh (by simp)
          | sent x' m' =>
            intro hev_n _
            simp only [Entry.event?, Option.some.injEq, Event.sent.injEq] at hev_n
            exact ⟨m', by rw [hev_n]⟩
          | received x' m' =>
            intro hev_n _; simp [Entry.event?] at hev_n
          | user t c =>
            intro hev_n _
            cases c <;> simp [Entry.event?] at hev_n
          | _ => intro hev_n _; simp [Entry.event?] at hev_n
        refine ⟨n, x, m, by omega, by rw [List.getElem?_eq_getElem hlt, hentry], hs, ho,
          fun l h1 h2 => ?_⟩
        have hl : l = n + 1 := by omega
        rw [hl, proj_take_succ tr n hlt, hev_n]
        simpa using hout

/-- **A send that occupies a position outstanding before it is not sent once** (RFC 6298
section 3): the stream send that last made the position outstanding is the other
transmission. -/
theorem not_sentOnce_of_outstanding {M : Type} (a : Agreed) (net : Network) (cfg : LocalConfig)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) (y : UInt32) (hshape : ShapeOk tr)
    (hev : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (hout : outstanding (sndState a (proj tr)) y = true)
    (hocc : occupies x.seg y = true) :
    ¬ sentOnce a (tr ++ [.sent x m]) tr.length x := by
  intro hso
  obtain ⟨j, z, m', hj, hz, hs, ho, hcont⟩ :=
    outstanding_witness a net cfg tr y hshape hev tr.length (Nat.le_refl _)
      (by rw [List.take_length]; exact hout)
  have hz' : (tr ++ [Entry.sent x m])[j]? = some (.sent z m') := by
    rw [List.getElem?_append_left hj]; exact hz
  have hs' : streamSend a (proj ((tr ++ [Entry.sent x m]).take j)) z.seg = true := by
    rw [List.take_append_of_le_length (Nat.le_of_lt hj)]; exact hs
  have := hso j (by simp; omega) (by omega) z m' hz' hs' y hocc (fun l h1 h2 => by
    have hmin : min tr.length j = j := by omega
    have hmax : max tr.length j = tr.length := by omega
    rw [hmin] at h1; rw [hmax] at h2
    rw [List.take_append_of_le_length h2]
    exact hcont l h1 h2)
  rw [ho] at this
  cases this

#print axioms not_sentOnce_of_outstanding

end TcpLayerTopRowRecoveryKarnOnce
