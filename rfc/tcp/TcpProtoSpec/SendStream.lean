import TcpProtoSpec.Handshake
import TcpProtoSpec.EndpointSatisfiable

/-!
# SND.NXT counts the stream: ISS + 1, the new data octets, the FIN

RFC 9293 §3.4: "the first data octet immediately following the header is
the lowest numbered, and the following octets are numbered consecutively";
§3.3.1: SND.NXT is the "send next" sequence number; §3.10.1 sets it to
ISS + 1 when the SYN goes out, and §3.4 "each segment is bound to as many
consecutive sequence numbers as there are octets of data and SYN or FIN flags
in the segment". So the sequence number of the octet the application gave
SEND at stream index `n` is ISS + 1 + n.

This file proves that of the rules of `TcpProtoSpec` and
`TcpProtoSpec.Endpoint`, for every log whose entries are each correct after
the ones before (`EventOk`):

* `nxt_sentNew`: once ISS is chosen, SND.NXT of `sndState` is
  ISS + 1 + `sentNew` (the new data octets the log sent), plus one once this
  side's FIN went out, and that FIN sits at ISS + 1 + `sentNew`.
* `sent_octets`: with `SendDataOk` (each new octet on the wire is the next
  octet of `sendStream`), every data octet of every segment of the stream
  this side sent, retransmissions included, sits at ISS + 1 + `m` and is
  octet `m` of `sendStream`.

The proof keeps, along the log, where SND.UNA, SND.NXT and each retained
octet of the retransmission queue (`sentOctets`) sit as offsets from the ISS,
with the bounds the window rules give: new data only inside the peer's
window, which is under 2^30 octets (RFC 7323 §2.3, a 16-bit field shifted by
at most 14), so every comparison the rules make is between offsets less than
2^31 apart and means what it means on whole numbers.
-/

namespace TcpProtoSpec.SendStream

open TcpProtoSpec

/-! ## Offsets from the ISS -/

theorem toNat_pos (s : UInt32) (k : Nat) :
    (s + UInt32.ofNat k).toNat = (s.toNat + k % 2 ^ 32) % 2 ^ 32 := by
  rw [UInt32.toNat_add, UInt32.toNat_ofNat']

theorem sub_pos (s : UInt32) (a b : Nat) :
    ((s + UInt32.ofNat b) - (s + UInt32.ofNat a)).toNat = (b % 2 ^ 32 + 2 ^ 32 - a % 2 ^ 32) % 2 ^ 32 := by
  have hs := s.toNat_lt
  rw [UInt32.toNat_sub, toNat_pos, toNat_pos]
  have h1 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  omega

theorem lt32_toNat (s t : UInt32) :
    lt32 s t = (decide (0 < (t - s).toNat) && decide ((t - s).toNat < 2 ^ 31)) := by
  rw [← SerialEquivalence.lt32_eq]; rfl

theorem inRange32_toNat (lo : UInt32) (n : Nat) (x : UInt32) :
    inRange32 lo n x = decide ((x - lo).toNat < n) := by
  rw [← SerialEquivalence.inRange32_eq]; rfl

theorem pos_add (s : UInt32) (a b : Nat) : s + UInt32.ofNat a + UInt32.ofNat b = s + UInt32.ofNat (a + b) := by
  rw [UInt32.add_assoc]
  congr 1
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

theorem pos_one (s : UInt32) (a : Nat) : s + 1 + UInt32.ofNat a = s + UInt32.ofNat (1 + a) := by
  rw [← pos_add]; rfl

/-- Two offsets less than a cycle apart name the same sequence number only
when they are equal. -/
theorem pos_inj (s : UInt32) {a b : Nat} (h : s + UInt32.ofNat a = s + UInt32.ofNat b)
    (hab : a ≤ b) (hd : b - a < 2 ^ 32) : a = b := by
  have := congrArg UInt32.toNat h
  rw [toNat_pos, toNat_pos] at this
  have hs := s.toNat_lt
  omega

theorem lt32_pos (s : UInt32) {a b : Nat} (hab : a ≤ b) (hd : b - a < 2 ^ 31) :
    lt32 (s + UInt32.ofNat a) (s + UInt32.ofNat b) = decide (a < b) := by
  rw [lt32_toNat, sub_pos]
  have e : (b % 2 ^ 32 + 2 ^ 32 - a % 2 ^ 32) % 2 ^ 32 = b - a := by omega
  rw [e]
  by_cases h : a < b
  · simp [h]; omega
  · simp [h]

theorem lt32_pos_rev (s : UInt32) {a b : Nat} (hab : a ≤ b) (hd : b - a ≤ 2 ^ 31) :
    lt32 (s + UInt32.ofNat b) (s + UInt32.ofNat a) = false := by
  rw [lt32_toNat, sub_pos]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  omega

theorem le32_pos (s : UInt32) {a b : Nat} (hab : a ≤ b) (hd : b - a < 2 ^ 31) :
    le32 (s + UInt32.ofNat a) (s + UInt32.ofNat b) = true := by
  unfold le32
  rcases Nat.lt_or_eq_of_le hab with h | h
  · rw [lt32_pos s hab hd]; simp [h]
  · subst h; simp

theorem le32_pos_rev (s : UInt32) {a b : Nat} (hab : a < b) (hd : b - a < 2 ^ 31) :
    le32 (s + UInt32.ofNat b) (s + UInt32.ofNat a) = false := by
  unfold le32
  rw [lt32_pos_rev s (Nat.le_of_lt hab) (by omega)]
  simp only [Bool.or_false, beq_eq_false_iff_ne, ne_eq]
  intro h
  have := pos_inj s h.symm (Nat.le_of_lt hab) (by omega)
  omega

/-- Every sequence number is the ISS plus an offset below one cycle. -/
theorem pos_of (s y : UInt32) : y = s + UInt32.ofNat (y - s).toNat := by
  apply UInt32.toNat_inj.mp
  rw [toNat_pos, UInt32.toNat_sub]
  have hs := s.toNat_lt
  have hy := y.toNat_lt
  omega

/-- An offset from `s` can be moved by whole cycles. -/
theorem pos_mod (s : UInt32) (a : Nat) : s + UInt32.ofNat a = s + UInt32.ofNat (a % 2 ^ 32) := by
  apply UInt32.toNat_inj.mp
  rw [toNat_pos, toNat_pos]
  omega

/-- `le32` in both directions is equality. -/
theorem le32_antisymm {x y : UInt32} (h1 : le32 x y = true) (h2 : le32 y x = true) : x = y := by
  unfold le32 at h1 h2
  rw [lt32_toNat] at h1 h2
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  rcases h1 with h1 | ⟨a1, b1⟩
  · exact h1
  rcases h2 with h2 | ⟨a2, b2⟩
  · exact h2.symm
  exfalso
  rw [UInt32.toNat_sub] at a1 b1 a2 b2
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  omega

theorem lt32_of_le32 {x y : UInt32} (h : le32 x y = true) : lt32 y x = false := by
  unfold le32 at h
  rw [lt32_toNat] at h ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  rcases h with h | ⟨a1, b1⟩
  · subst h; simp
  · rw [UInt32.toNat_sub] at a1 b1 ⊢
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    omega

/-! ## Counting new octets -/

theorem filter_ge_length (c i : Nat) :
    ((List.range i).filter (fun j => decide (c ≤ j))).length = i - c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : c ≤ i <;> simp [h] <;> omega


theorem sub_pos_le (s : UInt32) {a b : Nat} (hab : a ≤ b) (hd : b - a < 2 ^ 32) :
    ((s + UInt32.ofNat b) - (s + UInt32.ofNat a)).toNat = b - a := by
  rw [sub_pos]; omega

/-! ## One entry at a time -/

section Steps

variable (a : Agreed)

/-- The step of `sentOctets` for data octet `i` of a sent segment, as
`sentOctets` writes it. -/
def octetStep (t : Tx) (inside : Bool) (hs : List SentOctet) (i : Nat) : List SentOctet :=
  let y := t.seg.firstDataSeq + UInt32.ofNat i
  let e := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
  if hs.any (fun h => h.seq == y) then
    hs.map (fun h => if h.seq == y then
      { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e then e else h.keepUntil }
      else h)
  else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                count := 1, originalInWindow := inside, keepUntil := e }]

theorem sentOctets_sent (p : List Event) (t : Tx) :
    sentOctets a (p ++ [.sent t]) =
      if t.seg.header.flags.rst || keepAliveForm (sndState a p) t.seg then sentOctets a p
      else (List.range t.seg.data.length).foldl (octetStep t (match peerAckWindow a p with
        | none => false
        | some (ak, w) => (List.range t.seg.data.length).all
            (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i)))) (sentOctets a p) := by
  unfold sentOctets
  rw [Progress.withPrefix_append, List.foldl_append]
  rfl

theorem sentOctets_received (p : List Event) (r : Rx) :
    sentOctets a (p ++ [.received r]) =
      if lt32 (sndState a p).una (sndState a (p ++ [.received r])).una then
        (sentOctets a p).filter (fun h => !le32 h.keepUntil (sndState a (p ++ [.received r])).una)
      else sentOctets a p := by
  unfold sentOctets
  rw [Progress.withPrefix_append, List.foldl_append]
  rfl

theorem sentOctets_other (p : List Event) (e : Event) (he1 : e.tx? = none) (he2 : e.rx? = none) :
    sentOctets a (p ++ [e]) = sentOctets a p := by
  unfold sentOctets
  rw [Progress.withPrefix_append, List.foldl_append]
  cases e <;> simp_all [Event.tx?, Event.rx?]

theorem ourFinSeq_append (p : List Event) (e : Event) :
    ourFinSeq (p ++ [e]) = match ourFinSeq p with
      | some f => some f
      | none => match e with
        | .sent t => if t.seg.header.flags.fin && !t.seg.header.flags.rst then some (finSeqOf t.seg) else none
        | _ => none := by
  unfold ourFinSeq
  rw [Handshake.txs_snoc, List.find?_append]
  cases h : (txs p).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
  | some f => simp
  | none =>
    cases e with
    | sent t =>
      simp only [Event.tx?, Option.toList_some, Option.none_or, Option.map_none]
      by_cases hf : (t.seg.header.flags.fin && !t.seg.header.flags.rst) = true
      · simp [List.find?, hf]
      · simp [List.find?, hf]
    | _ => simp [Event.tx?]

theorem lt32_self (x : UInt32) : lt32 x x = false := by
  rw [lt32_toNat, UInt32.sub_self]; rfl

/-- What the retransmission queue holds once the first `n` data octets of a
sent segment are entered: each entry is an earlier one, at the same position
with the same octet, its `keepUntil` moved to the segment's end only when
that is later and the segment carries its position; or one of the segment's
octets that was not held before, kept until the segment's end. -/
theorem octetStep_fold (t : Tx) (inside : Bool) (O : List SentOctet) (n : Nat) :
    (∀ h ∈ O, ∃ h' ∈ (List.range n).foldl (octetStep t inside) O, h'.seq = h.seq) ∧
    ∀ h' ∈ (List.range n).foldl (octetStep t inside) O,
      (∃ h ∈ O, h'.seq = h.seq ∧ h'.value = h.value ∧
        (h'.keepUntil = h.keepUntil ∨
          (h'.keepUntil = t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length ∧
            lt32 h.keepUntil (t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length) = true ∧
            ∃ i < n, h.seq = t.seg.firstDataSeq + UInt32.ofNat i))) ∨
      (∃ i < n, h'.seq = t.seg.firstDataSeq + UInt32.ofNat i ∧ h'.value = t.seg.data.getD i 0 ∧
        h'.keepUntil = t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length ∧
        O.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = false) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    refine ⟨fun h hh => ⟨h, hh, rfl⟩, fun h' hh => ?_⟩
    left
    exact ⟨h', hh, rfl, rfl, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨ihB, ihA⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hR : (List.range n).foldl (octetStep t inside) O = R at ihA ihB
    unfold octetStep
    simp only
    split
    · rename_i hany
      refine ⟨fun h hh => ?_, fun h'' hh'' => ?_⟩
      · obtain ⟨h', hm, hs⟩ := ihB h hh
        refine ⟨_, List.mem_map_of_mem hm, ?_⟩
        split <;> simp [hs]
      · obtain ⟨h', hm, rfl⟩ := List.mem_map.1 hh''
        rcases ihA h' hm with ⟨h, hO, hs, hv, hk⟩ | ⟨i, hi, hs, hv, hk, hfresh⟩
        · left
          refine ⟨h, hO, ?_, ?_, ?_⟩
          · split <;> simp [hs]
          · split <;> simp [hv]
          · by_cases hy : (h'.seq == t.seg.firstDataSeq + UInt32.ofNat n) = true
            · simp only [hy, ↓reduceIte]
              rcases hk with hk | ⟨hk, hlt, j, hj, hjs⟩
              · by_cases hl : lt32 h'.keepUntil (t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length) = true
                · simp only [hl, ↓reduceIte]
                  right
                  refine ⟨trivial, by rw [← hk]; exact hl, n, Nat.lt_succ_self n, ?_⟩
                  rw [← hs]; exact beq_iff_eq.1 hy
                · simp only [hl, Bool.false_eq_true, ↓reduceIte]
                  left; exact hk
              · rw [hk, lt32_self]
                simp only [Bool.false_eq_true, ↓reduceIte]
                right; exact ⟨trivial, hlt, j, by omega, hjs⟩
            · simp only [hy, Bool.false_eq_true, ↓reduceIte]
              rcases hk with hk | ⟨hk, hlt, j, hj, hjs⟩
              · left; exact hk
              · right; exact ⟨hk, hlt, j, by omega, hjs⟩
        · right
          refine ⟨i, by omega, ?_, ?_, ?_, hfresh⟩
          · split <;> simp [hs]
          · split <;> simp [hv]
          · split
            · rw [hk, lt32_self]; simp
            · exact hk
    · rename_i hany
      refine ⟨fun h hh => ?_, fun h'' hh'' => ?_⟩
      · obtain ⟨h', hm, hs⟩ := ihB h hh
        exact ⟨h', List.mem_append_left _ hm, hs⟩
      · rcases List.mem_append.1 hh'' with hm | hm
        · rcases ihA h'' hm with ⟨h, hO, hs, hv, hk⟩ | ⟨i, hi, hs, hv, hk, hfresh⟩
          · left
            refine ⟨h, hO, hs, hv, ?_⟩
            rcases hk with hk | ⟨hk, hlt, j, hj, hjs⟩
            · left; exact hk
            · right; exact ⟨hk, hlt, j, by omega, hjs⟩
          · right; exact ⟨i, by omega, hs, hv, hk, hfresh⟩
        · simp only [List.mem_singleton] at hm
          subst hm
          right
          refine ⟨n, Nat.lt_succ_self n, rfl, rfl, rfl, ?_⟩
          apply Bool.eq_false_iff.2
          intro hO
          obtain ⟨h, hO, hy⟩ := List.any_eq_true.1 hO
          obtain ⟨h', hm, hs⟩ := ihB h hO
          apply hany
          exact List.any_eq_true.2 ⟨h', hm, by rw [hs]; exact hy⟩

/-- Once the first `n` data octets of a sent segment are entered, the
queue holds each of their positions, with the octet the segment carried at
that position or the octet held there before. -/
theorem octetStep_fold_mem (t : Tx) (inside : Bool) (O : List SentOctet) (n : Nat) :
    ∀ i < n, ∃ h' ∈ (List.range n).foldl (octetStep t inside) O,
      h'.seq = t.seg.firstDataSeq + UInt32.ofNat i ∧
      ((∃ j < n, t.seg.firstDataSeq + UInt32.ofNat j = t.seg.firstDataSeq + UInt32.ofNat i ∧
          h'.value = t.seg.data.getD j 0) ∨
        ∃ h ∈ O, h.seq = t.seg.firstDataSeq + UInt32.ofNat i ∧ h'.value = h.value) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hA := (octetStep_fold t inside O n).2
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hR : (List.range n).foldl (octetStep t inside) O = R at ih hA
    intro i hi
    unfold octetStep
    simp only
    split
    · rename_i hany
      by_cases hin : i < n
      · obtain ⟨h', hm, hs, hv⟩ := ih i hin
        refine ⟨_, List.mem_map_of_mem hm, by split <;> simp [hs], ?_⟩
        have hval : (if h'.seq == t.seg.firstDataSeq + UInt32.ofNat n then
            { h' with count := h'.count + 1, keepUntil := if lt32 h'.keepUntil (t.seg.firstDataSeq +
              UInt32.ofNat t.seg.data.length) then t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
              else h'.keepUntil } else h').value = h'.value := by split <;> rfl
        rw [hval]
        rcases hv with ⟨j, hj, hy, hvj⟩ | hv
        · exact Or.inl ⟨j, by omega, hy, hvj⟩
        · exact Or.inr hv
      · have hin : i = n := by omega
        subst hin
        obtain ⟨h'', hm, hy⟩ := List.any_eq_true.1 hany
        refine ⟨_, List.mem_map_of_mem hm, by simp [beq_iff_eq.1 hy], ?_⟩
        have hval : (if h''.seq == t.seg.firstDataSeq + UInt32.ofNat i then
            { h'' with count := h''.count + 1, keepUntil := if lt32 h''.keepUntil (t.seg.firstDataSeq +
              UInt32.ofNat t.seg.data.length) then t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
              else h''.keepUntil } else h'').value = h''.value := by split <;> rfl
        rw [hval]
        rcases hA h'' hm with ⟨h, hO, hs, hv, -⟩ | ⟨j, hj, hs, hv, -, -⟩
        · exact Or.inr ⟨h, hO, by rw [← hs]; exact beq_iff_eq.1 hy, hv⟩
        · exact Or.inl ⟨j, by omega, by rw [← hs]; exact beq_iff_eq.1 hy, hv⟩
    · by_cases hin : i < n
      · obtain ⟨h', hm, hs, hv⟩ := ih i hin
        refine ⟨h', List.mem_append_left _ hm, hs, ?_⟩
        rcases hv with ⟨j, hj, hy, hvj⟩ | hv
        · exact Or.inl ⟨j, by omega, hy, hvj⟩
        · exact Or.inr hv
      · have hin : i = n := by omega
        subst hin
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl,
          Or.inl ⟨i, by omega, rfl, rfl⟩⟩

end Steps

/-! ## Facts about one log -/

/-- Induction from the end of a list. -/
theorem snoc_induct {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l e, P l → P (l ++ [e])) : ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  generalize l.reverse = m
  induction m with
  | nil => exact nil
  | cons x r ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem allOk_snoc {Q : List Event × Event → Prop} {p : List Event} {e : Event}
    (h : ∀ pe ∈ withPrefix (p ++ [e]), Q pe) : (∀ pe ∈ withPrefix p, Q pe) ∧ Q (p, e) := by
  rw [Progress.withPrefix_append] at h
  exact ⟨fun pe hm => h pe (List.mem_append_left _ hm), h (p, e) (by simp)⟩

section Log

variable {a : Agreed} {net : Network} {cfg : LocalConfig}

theorem phase_noPeerSyn {p : List Event} (h : peerSyn p = none) :
    phase a p = .start ∨ phase a p = .synSent := by
  unfold phase established
  simp only [h, Option.isSome_none, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem synced_peerSyn {p : List Event} (h : synced a p = true) : (peerSyn p).isSome = true := by
  cases hps : peerSyn p with
  | some _ => rfl
  | none =>
    unfold synced at h
    rcases phase_noPeerSyn (a := a) hps with hp | hp <;> rw [hp] at h <;> cases h

theorem peerSyn_received (p : List Event) (r : Rx) :
    peerSyn (p ++ [.received r]) = match peerSyn p with
      | some ps => some ps
      | none => if r.seg.isSyn && r.d.action == .process then some r else none := by
  unfold peerSyn
  rw [Handshake.rxs_snoc, List.find?_append]
  cases (rxs p).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | some ps => rfl
  | none =>
    simp only [Event.rx?, Option.toList_some, Option.none_or]
    by_cases h : (r.seg.isSyn && r.d.action == .process) = true
    · simp [List.find?, h]
    · simp [List.find?, h]

theorem peerSyn_notReceived (p : List Event) (e : Event) (he : e.rx? = none) :
    peerSyn (p ++ [e]) = peerSyn p := by
  unfold peerSyn
  rw [Handshake.rxs_snoc, he]
  simp

/-- An <RST> this side sends has no SYN. -/
theorem rst_no_syn {p : List Event} {x : Tx} (h : SendRules net cfg a p x)
    (hrst : x.seg.header.flags.rst = true) : x.seg.header.flags.syn = false := by
  unfold SendRules at h
  have h3 := h.2.2.1
  cases ho : owedReplies a p with
  | nil =>
    rw [ho] at h3
    exact (h3 hrst).2.2.2
  | cons q rest =>
    rw [ho] at h3
    rcases h3 with hq | ⟨_, hany⟩ | ⟨_, _, _, _, hs⟩
    · cases q with
      | ack _ => simp [ReplyOk, hrst] at hq
      | ackData => simp [ReplyOk, hrst] at hq
      | synAck => simp [ReplyOk, hrst] at hq
      | rst o => exact hq.2.2.2.2.1
    · obtain ⟨q', -, hq'⟩ := List.any_eq_true.mp hany
      cases q' with
      | rst o => exact (of_decide_eq_true hq').2.2.2.2.1
      | ack _ | ackData | synAck => cases hq'
    · exact hs

/-- SYN-SENT is left only by processing a SYN: an ACK that acknowledges this
side's SYN is processed only once the peer's SYN is (§3.10.7.3: in SYN-SENT
a segment without SYN is dropped). So once this side's SYN is acknowledged,
the peer's SYN segment is known. -/
theorem synAcked_peerSyn : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
    (sndState a p).synAcked = true → (peerSyn p).isSome = true := by
  refine snoc_induct (by simp [sndState, withPrefix, withPrefixAux, SndState.init]) ?_
  intro p e ih hall hsa
  obtain ⟨hpre, hev⟩ := allOk_snoc hall
  have ih := ih hpre
  rw [ZeroWindow.sndState_append] at hsa
  cases e with
  | received r =>
    rw [peerSyn_received]
    cases hps : peerSyn p with
    | some ps => rfl
    | none =>
      simp only [hps, Option.isSome_none, Bool.false_eq_true, imp_false] at ih
      unfold sndStep at hsa
      simp only at hsa
      split at hsa
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hproc, hack⟩, _⟩ := hc
        have hrecv := hev.2.2.2.2.2.2
        simp only at hrecv
        obtain ⟨-, -, -, -, -, -, -, hact, -⟩ := hrecv
        split at hact
        · rw [hproc] at hact; cases hact
        · unfold ActionOk at hact
          have hph : phase a p = .start ∨ phase a p = .synSent := phase_noPeerSyn hps
          simp only at hact
          split at hact
          · rw [hproc] at hact; cases hact
          · rcases hph with hph | hph <;> rw [hph] at hact <;> simp only at hact
            · by_cases hs : r.seg.header.flags.syn = true
              · simp [Segment.isSyn, hs, hproc]
              · exfalso
                revert hact
                rw [hproc]
                split <;> simp_all
            · by_cases hs : r.seg.header.flags.syn = true
              · simp [Segment.isSyn, hs, hproc]
              · exfalso
                revert hact
                rw [hproc]
                split <;> (try split) <;> simp_all
      · split at hsa <;> exact absurd hsa ih
  | sent x =>
    rw [peerSyn_notReceived _ _ rfl]
    apply ih
    unfold sndStep at hsa
    simp only at hsa
    split at hsa
    · exact hsa
    · split at hsa
      · split at hsa
        · exact hsa
        · exact hsa
      · exact hsa
  | _ => rw [peerSyn_notReceived _ _ rfl]; exact ih hsa

theorem iss_stays (p : List Event) (e : Event) {s : UInt32} (h : (sndState a p).iss = some s) :
    (sndState a (p ++ [e])).iss = some s := by
  rw [ZeroWindow.sndState_append]; exact Handshake.iss_step _ _ h

theorem iss_none_before {p : List Event} {e : Event} (h : (sndState a (p ++ [e])).iss = none) :
    (sndState a p).iss = none := by
  cases hi : (sndState a p).iss with
  | none => rfl
  | some s => rw [iss_stays p e hi] at h; cases h

/-! ## Facts of one segment -/

/-- A segment this side sends carries at most 65535 octets of data: the IP
layer bounds the whole segment (`maxSegmentLen`). -/
theorem data_le {p : List Event} {x : Tx} (h : SendOk net cfg a p x) : x.seg.data.length ≤ 65535 := by
  obtain ⟨_, hmax, _, _, _, os, _, hseg⟩ := (Wire.decode_ok_iff net x.bytes x.seg).1 h.1.1
  have hdata : x.seg.data.length ≤ x.bytes.length := by
    rw [hseg]; simp [payload]
  have hnet : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
  omega

/-- SEG.SEQ + SEG.LEN is the first data octet's sequence number plus the
data and the FIN (§3.4). -/
theorem seq_segLen (g : Segment) :
    g.header.seq + UInt32.ofNat g.segLen = g.firstDataSeq + UInt32.ofNat (g.data.length + g.header.flags.fin.toNat) := by
  unfold Segment.segLen Segment.firstDataSeq
  cases g.header.flags.syn <;> cases g.header.flags.fin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true]
  all_goals rw [pos_one]; congr 2; omega

/-- The FIN of a segment sits just after its data. -/
theorem finSeqOf_eq (g : Segment) (h : g.header.flags.fin = true) :
    finSeqOf g = g.firstDataSeq + UInt32.ofNat g.data.length := by
  unfold finSeqOf Segment.segLen Segment.firstDataSeq
  rw [h]
  cases g.header.flags.syn <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals first | (rw [pos_one]; congr 2; omega) | (congr 2)

theorem sndShift_of_agreed {v : IpVersion} {r : Nat} {p : List Event} (h : AgreedOk v r p a) :
    sndShiftNow a p ≤ maxShift := by
  unfold sndShiftNow
  split
  · rename_i hs
    simp only [Bool.and_eq_true] at hs
    have h2 := (h.2 hs.1).1
    split at h2
    · simp only [hs.2, ↓reduceIte] at h2
      obtain ⟨_, ps, _, sc, _, he⟩ := h2
      rw [he]; exact Nat.min_le_right _ _
    · rcases h2 with ⟨⟨_, h0⟩, _⟩ | ⟨_, ⟨ps, _, sc, _, he⟩, _⟩
      · rw [h0]; decide
      · rw [he]; exact Nat.min_le_right _ _
  · decide

/-- Snd.Wind.Shift is at most 14 (RFC 7323 §2.3). -/
theorem sndShift_le : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
    sndShiftNow a p ≤ maxShift := by
  refine snoc_induct (fun _ => by simp [sndShiftNow, handshakeSeen, peerSyn, rxs, maxShift]) ?_
  intro p e _ hall
  exact sndShift_of_agreed (allOk_snoc hall).2.1

/-- The window a segment offers is below 2^30 octets: a 16-bit field
shifted by at most 14 (RFC 7323 §2.3). -/
theorem peerWindow_lt (g : Segment) {k : Nat} (hk : k ≤ maxShift) : peerWindow g k < 2 ^ 30 := by
  unfold peerWindow
  have hw := g.header.window.toNat_lt
  split
  · omega
  · have : 2 ^ k ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hk
    have : g.header.window.toNat * 2 ^ k ≤ g.header.window.toNat * 2 ^ 14 := Nat.mul_le_mul_left _ this
    have h16 : g.header.window.toNat < 65536 := hw
    omega

/-- A SYN goes out only before this side's SYN is acknowledged: an initial
<SYN> before the peer's SYN is processed, a <SYN,ACK> in SYN-RECEIVED. -/
theorem syn_not_synAcked {p : List Event} {x : Tx} (h : SendRules net cfg a p x)
    (hsa : (sndState a p).synAcked = true → (peerSyn p).isSome = true)
    (hsyn : x.seg.header.flags.syn = true) : (sndState a p).synAcked = false := by
  unfold SendRules at h
  obtain ⟨-, -, -, -, hnoack, hack, -⟩ := h
  cases hsa' : (sndState a p).synAcked
  · rfl
  · exfalso
    have hps := hsa hsa'
    cases ha : x.seg.header.flags.ack
    · rcases hnoack hsyn ha with hp | hp <;>
      · unfold phase established at hp
        simp [hps, hsa'] at hp
    · have hp := (hack hsyn ha).2.1
      rw [hsa'] at hp; cases hp

/-- The sequence number the ISS is, `s`, together with any `y` names an
offset of `y` from `s`. -/
theorem offset_eq {s y : UInt32} {k : Nat} (h : y = s + UInt32.ofNat k) (hk : k < 2 ^ 32) :
    (y - s).toNat = k := by
  rw [h, UInt32.toNat_sub, toNat_pos]
  have hs := s.toNat_lt
  omega

/-! ## Where the octets of a sent segment sit -/

/-- A data octet of a segment sent after ISS `s`, with SND.NXT at offset
`K`, is either in the retransmission queue, at an offset at most `N` and not
far below SND.UNA's offset `U`, or new, at SND.NXT or later within the
segment's length (`SendSequenceOk`). -/
theorem octet_offset {s y : UInt32} {O : List SentOctet} {N U K len : Nat}
    (hO : ∀ h ∈ O, ∃ m kU, h.seq = s + UInt32.ofNat (1 + m) ∧ m < N ∧ U < kU ∧ kU ≤ 1 + m + 65535)
    (hnew : O.any (fun h => h.seq == y) = false → inRange32 (s + UInt32.ofNat K) len y = true) :
    ∃ k, y = s + UInt32.ofNat k ∧
      ((O.any (fun h => h.seq == y) = true ∧ U ≤ k + 65535 ∧ k ≤ N) ∨
       (O.any (fun h => h.seq == y) = false ∧ K ≤ k ∧ k < K + len)) := by
  cases hany : O.any (fun h => h.seq == y)
  · obtain ⟨c, hc, hy⟩ := EndpointSatisfiable.inRange32_some (hnew hany)
    exact ⟨K + c, by rw [hy, pos_add], Or.inr ⟨rfl, by omega, by omega⟩⟩
  · obtain ⟨h, hm, hy⟩ := List.any_eq_true.1 hany
    obtain ⟨m, kU, hs, hmN, hU, hk⟩ := hO h hm
    exact ⟨1 + m, by rw [← beq_iff_eq.1 hy, hs], Or.inl ⟨rfl, by omega, by omega⟩⟩

/-- The data octets of a segment sit at consecutive offsets from the ISS
(§3.4): those already held come first, then the new ones, from SND.NXT on. -/
theorem classify {s base : UInt32} {O : List SentOctet} {N U K len : Nat}
    (hO : ∀ h ∈ O, ∃ m kU, h.seq = s + UInt32.ofNat (1 + m) ∧ m < N ∧ U < kU ∧ kU ≤ 1 + m + 65535)
    (hK : 1 + N ≤ K) (hUK : U ≤ K) (hKU : K ≤ U + 2 ^ 30 + 2 ^ 17) (hlen : len ≤ 65535) (hlen0 : 0 < len)
    (hnew : ∀ i < len, O.any (fun h => h.seq == base + UInt32.ofNat i) = false →
      inRange32 (s + UInt32.ofNat K) len (base + UInt32.ofNat i) = true) :
    ∃ k0, base = s + UInt32.ofNat k0 ∧ U ≤ k0 + 65535 ∧ k0 ≤ K ∧ ∀ i < len,
      (O.any (fun h => h.seq == base + UInt32.ofNat i) = true ∧ k0 + i ≤ N) ∨
      (O.any (fun h => h.seq == base + UInt32.ofNat i) = false ∧ K ≤ k0 + i) := by
  obtain ⟨k0, hk0, h0⟩ := octet_offset hO (hnew 0 hlen0)
  have hb : base = s + UInt32.ofNat k0 := by simpa using hk0
  have hk0r : U ≤ k0 + 65535 ∧ k0 < K + len := by
    rcases h0 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
  have hall : ∀ i < len, (O.any (fun h => h.seq == base + UInt32.ofNat i) = true ∧ k0 + i ≤ N) ∨
      (O.any (fun h => h.seq == base + UInt32.ofNat i) = false ∧ K ≤ k0 + i ∧ k0 + i < K + len) := by
    intro i hi
    obtain ⟨k, hk, hc⟩ := octet_offset hO (hnew i hi)
    have hpos : base + UInt32.ofNat i = s + UInt32.ofNat (k0 + i) := by rw [hb, pos_add]
    rw [hpos] at hk
    have hkr : U ≤ k + 65535 ∧ k < K + len := by
      rcases hc with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> omega
    have heq : k0 + i = k := by
      rcases Nat.le_total (k0 + i) k with h | h
      · exact pos_inj s hk h (by omega)
      · exact (pos_inj s hk.symm h (by omega)).symm
    rw [← heq] at hc
    rcases hc with ⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  refine ⟨k0, hb, hk0r.1, ?_, fun i hi => ?_⟩
  · by_contra hgt
    rcases hall (len - 1) (by omega) with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  · rcases hall i hi with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- Counting the octets a classified segment sends for the first time. -/
theorem count_new {c len : Nat} {P : Nat → Bool} (hP : ∀ i < len, P i = decide (c ≤ i)) (n : Nat) (hn : n ≤ len) :
    ((List.range n).filter P).length = n - c := by
  rw [← filter_ge_length c n]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  exact hP i (by omega)

/-! ## Before this side picks its ISS -/

/-- What holds before this side's first SYN: nothing in the retransmission
queue, no FIN, no SYN, nothing acknowledged; no ACK owed that may carry data;
and once the peer's SYN is processed the <SYN,ACK> is owed (§3.10.7.2), until
the connection ends. -/
structure NoIss (a : Agreed) (p : List Event) : Prop where
  octets : sentOctets a p = []
  wnd : (sndState a p).wnd = none
  fin : ourFinSeq p = none
  syns : ourSyns p = []
  synAcked : (sndState a p).synAcked = false
  noAckData : Reply.ackData ∉ owedReplies a p
  synAck : (peerSyn p).isSome = true → ended p = true ∨ awaitingRstClose p = true ∨
    pendingAbort a p = true ∨ Reply.synAck ∈ owedReplies a p

theorem iss_none_of_ourSyns_nil {a : Agreed} :
    ∀ p : List Event, ourSyns p = [] → (sndState a p).iss = none := by
  refine snoc_induct (fun _ => rfl) ?_
  intro p e ih h
  rw [ZeroWindow.sndState_append]
  cases e with
  | sent x =>
    rw [Handshake.ourSyns_sent] at h
    have ⟨hp, hx⟩ : ourSyns p = [] ∧ x.seg.isSyn = false := by
      cases hs : x.seg.isSyn with
      | true => simp [hs] at h
      | false => simp [hs] at h; exact ⟨h, rfl⟩
    have h0 := ih hp
    unfold sndStep
    dsimp only
    split
    · exact h0
    · simp [h0, hx]
  | received r =>
    rw [Handshake.ourSyns_notSent _ _ rfl] at h
    have h0 := ih h
    unfold sndStep; simp [h0]
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ =>
    rw [Handshake.ourSyns_notSent _ _ rfl] at h
    exact ih h

/-- Before this side picks its ISS, a segment it sends is an <RST>, its first
SYN, or an empty ACK owed as a reply: §3.10.7.2 owes the <SYN,ACK> first, and
the other replies owed then (`Reply.ack`) carry no data and no FIN. -/
theorem noIss_send {p : List Event} {x : Tx} (hn : NoIss a p) (hev : EventOk net cfg a (p, .sent x)) :
    x.seg.header.flags.rst = true ∨ (x.seg.header.flags.syn = true ∧ x.seg.header.flags.rst = false) ∨
    (x.seg.header.flags.syn = false ∧ x.seg.header.flags.rst = false ∧ x.seg.header.flags.fin = false ∧
      x.seg.data = [] ∧ ∃ rc rest, owedReplies a p = .ack rc :: rest) := by
  obtain ⟨-, hend, -, hpa, -, -, hsend⟩ := hev
  simp only at hsend
  have hr := hsend.2.1
  unfold SendRules at hr
  obtain ⟨-, -, howed, -, -, -, hnon, -⟩ := hr
  cases hrst : x.seg.header.flags.rst
  · cases hsyn : x.seg.header.flags.syn
    · right; right
      refine ⟨rfl, rfl, ?_⟩
      cases ho : owedReplies a p with
      | nil =>
        exfalso
        have hps := synced_peerSyn (hnon hsyn hrst).1
        rcases hn.synAck hps with h | h | h | h
        · rw [hend] at h; cases h
        · obtain ⟨r, -, -, ho'⟩ := ResetProgress.owed_of_awaiting a p h hend
          rw [ho] at ho'; cases ho'
        · obtain ⟨t, ht⟩ := hpa h; cases ht
        · rw [ho] at h; cases h
      | cons q rest =>
        rw [ho] at howed
        simp only at howed
        rcases howed with hq | ⟨h, -⟩ | ⟨h, -⟩
        · cases q with
          | ack rc =>
            have hiss0 : (sndState a p).iss = none := iss_none_of_ourSyns_nil p hn.syns
            have ⟨hfin, hdata⟩ := hq.2.2.2.2.2 hiss0
            exact ⟨hfin, hdata, rc, rest, rfl⟩
          | ackData => exact absurd (by rw [ho]; simp) hn.noAckData
          | synAck => rw [hq.1] at hsyn; cases hsyn
          | rst o => rw [hq.2.2.2.1] at hrst; cases hrst
        · rw [h] at hrst; cases hrst
        · rw [h] at hrst; cases hrst
    · right; left; exact ⟨rfl, rfl⟩
  · left; rfl

theorem pendingAbort_sent_noRst (p : List Event) (x : Tx) (h : x.seg.header.flags.rst = false) :
    pendingAbort a (p ++ [.sent x]) = false := by
  unfold pendingAbort
  simp [h]

theorem pendingAbort_sent_reply (p : List Event) (x : Tx) {o : Segment} {rest : List Reply}
    (ho : owedReplies a p = .rst o :: rest) (hf : RstFormOk o x.seg) :
    pendingAbort a (p ++ [.sent x]) = false := by
  unfold pendingAbort
  simp only [List.getLast?_concat, List.dropLast_concat, ho]
  simp [hf]

theorem pendingAbort_sent_own (p : List Event) (x : Tx) (h : x.seg.header.flags.rst = true)
    (hn : ∀ o, Reply.rst o ∈ owedReplies a p → ¬RstFormOk o x.seg) :
    pendingAbort a (p ++ [.sent x]) = true := by
  unfold pendingAbort
  simp only [List.getLast?_concat, List.dropLast_concat, h, Bool.true_and,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  intro q hq
  cases q with
  | rst o => simp [hn o hq]
  | ack _ | ackData | synAck => simp

theorem owed_sent (p : List Event) (x : Tx) {q : Reply} {rest : List Reply}
    (ho : owedReplies a p = q :: rest) (hrst : x.seg.header.flags.rst = false) :
    owedReplies a (p ++ [.sent x]) = rest.filter (fun r => !(q.coalesces x.seg r)) := by
  rw [ResetProgress.owedReplies_append, ho]
  simp [owedStep, hrst]

theorem pendingAbort_notSent (p : List Event) (e : Event) (he : e.tx? = none) :
    pendingAbort a (p ++ [e]) = false := by
  unfold pendingAbort
  cases e <;> simp_all [Event.tx?]

theorem ourSyns_received (p : List Event) (r : Rx) : ourSyns (p ++ [.received r]) = ourSyns p := by
  simp [ourSyns, Handshake.txs_snoc, Event.tx?]

theorem ourFinSeq_notSent (p : List Event) (e : Event) (he : e.tx? = none) :
    ourFinSeq (p ++ [e]) = ourFinSeq p := by
  rw [ourFinSeq_append]
  cases h : ourFinSeq p with
  | some f => rfl
  | none => cases e <;> simp_all [Event.tx?]

/-- `NoIss` holds until this side picks its ISS. -/
theorem noIss_inv : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
    (sndState a p).iss = none → NoIss a p := by
  refine snoc_induct (fun _ _ => ⟨by simp [sentOctets, withPrefix, withPrefixAux],
    by simp [sndState, withPrefix, withPrefixAux, SndState.init], by simp [ourFinSeq, txs], by simp [ourSyns, txs],
    by simp [sndState, withPrefix, withPrefixAux, SndState.init],
    by simp [owedReplies, withPrefix, withPrefixAux],
    by simp [peerSyn, rxs]⟩) ?_
  intro p e ih hall hiss
  obtain ⟨hpre, hev⟩ := allOk_snoc hall
  have hiss0 := iss_none_before hiss
  have hn := ih hpre hiss0
  have hsa' : (sndState a (p ++ [e])).synAcked = false := by
    rw [ZeroWindow.sndState_append]
    unfold sndStep
    cases e with
    | sent x =>
      simp only
      split
      · exact hn.synAcked
      · rw [hiss0]; simp only
        split
        · rename_i hsyn
          rw [ZeroWindow.sndState_append] at hiss
          unfold sndStep at hiss
          simp only [hiss0] at hiss
          split at hiss
          · rename_i h; simp_all
          · simp at hiss
        · exact hn.synAcked
    | received r => simp only [hiss0, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hn.synAcked
    | _ => exact hn.synAcked
  have hwnd' : (sndState a (p ++ [e])).wnd = none := by
    rw [ZeroWindow.sndState_append]
    unfold sndStep
    cases e with
    | sent x =>
      simp only
      split
      · exact hn.wnd
      · rw [hiss0]; simp only
        split
        · exact hn.wnd
        · exact hn.wnd
    | received r => simp only [hiss0, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hn.wnd
    | _ => exact hn.wnd
  have hend := hev.2.1
  have haw := hev.2.2.1
  have hpa := hev.2.2.2.1
  cases e with
  | sent x =>
    have hka : keepAliveForm (sndState a p) x.seg = false := by
      simp [keepAliveForm, hn.synAcked]
    -- the first SYN would have chosen the ISS
    have hcases := noIss_send hn hev
    have hnotsyn : x.seg.header.flags.rst = true ∨ x.seg.header.flags.syn = false := by
      rcases hcases with h | ⟨hs, hr⟩ | ⟨hs, -⟩
      · left; exact h
      · exfalso
        rw [ZeroWindow.sndState_append] at hiss
        unfold sndStep at hiss
        simp [hr, hka, hiss0, Segment.isSyn, hs] at hiss
      · right; exact hs
    have hrules := hev.2.2.2.2.2.2.2.1
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_sent]
      rcases hcases with h | ⟨hs, hr⟩ | ⟨-, -, -, hd, -⟩
      · simp [h, hn.octets]
      · rcases hnotsyn with h' | h'
        · rw [h'] at hr; cases hr
        · rw [h'] at hs; cases hs
      · split
        · exact hn.octets
        · rw [hd]; simp [hn.octets]
    · rw [ourFinSeq_append, hn.fin]
      simp only
      rcases hcases with h | ⟨hs, hr⟩ | ⟨-, -, hf, -⟩
      · simp [h]
      · rcases hnotsyn with h' | h'
        · rw [h'] at hr; cases hr
        · rw [h'] at hs; cases hs
      · simp [hf]
    · rw [Handshake.ourSyns_sent, hn.syns]
      have : x.seg.isSyn = false := by
        rcases hnotsyn with h | h
        · exact rst_no_syn hrules h
        · exact h
      simp [this]
    · rw [ResetProgress.owedReplies_append]
      intro hm
      apply hn.noAckData
      unfold owedStep at hm
      have hsub : ∀ (l l' : List Reply), removeAnsweredRst x.seg l = some l' →
          ∀ r', r' ∈ l' → r' ∈ l := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons u v ihv =>
          intro l' h r' hr'
          cases u with
          | rst orig =>
            simp only [removeAnsweredRst] at h
            split at h
            · cases h; exact List.mem_cons_of_mem _ hr'
            · simp only [Option.map_eq_some_iff] at h
              obtain ⟨w, hw, rfl⟩ := h
              rcases List.mem_cons.mp hr' with rfl | h2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ihv w hw r' h2)
          | ack _ | ackData | synAck =>
            simp only [removeAnsweredRst, Option.map_eq_some_iff] at h
            obtain ⟨w, hw, rfl⟩ := h
            rcases List.mem_cons.mp hr' with rfl | h2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ihv w hw r' h2)
      have hpop : ∀ (l : List Reply) (r' : Reply),
          r' ∈ (match l with
            | [] => []
            | r :: rest => if r.isAck then rest.filter (fun (q : Reply) => !q.isAck) else rest) →
          r' ∈ l := by
        intro l r' hr'
        cases l with
        | nil => cases hr'
        | cons u v =>
          dsimp only at hr'
          split at hr'
          · exact List.mem_cons_of_mem _ (List.mem_of_mem_filter hr')
          · exact List.mem_cons_of_mem _ hr'
      dsimp only at hm
      split at hm
      · cases hrm : removeAnsweredRst x.seg (owedReplies a p) with
        | some o' => rw [hrm] at hm; exact hsub _ _ hrm _ hm
        | none => rw [hrm] at hm; exact hpop _ _ hm
      · cases ho : owedReplies a p with
        | nil => simp [ho] at hm
        | cons q rest =>
          rw [ho] at hm
          exact List.mem_cons_of_mem _ (List.mem_of_mem_filter hm)
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      have hj := hn.synAck hps
      rcases hj with h | h | h | h
      · rw [hend] at h; cases h
      · left; rw [ResetProgress.ended_append]; simp [h]
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · cases ho : owedReplies a p with
        | nil => rw [ho] at h; cases h
        | cons q rest =>
          rw [ho] at h
          have hin : q ≠ .synAck → Reply.synAck ∈ rest := fun hq => by
            rcases List.mem_cons.1 h with h | h
            · exact absurd h.symm hq
            · exact h
          by_cases hrst : x.seg.header.flags.rst = true
          · by_cases hform : ∃ o, Reply.rst o ∈ owedReplies a p ∧ RstFormOk o x.seg
            · obtain ⟨o, hom, hf⟩ := hform
              right; right; right
              have hrm_syn : ∀ (l : List Reply),
                  Reply.synAck ∈ l →
                  (∃ o, Reply.rst o ∈ l ∧ RstFormOk o x.seg) →
                  ∃ o', removeAnsweredRst x.seg l = some o' ∧ Reply.synAck ∈ o' := by
                intro l
                induction l with
                | nil => intro hs _; cases hs
                | cons u v ihv =>
                  intro hs ⟨o0, ho0, hrf0⟩
                  cases u with
                  | rst orig =>
                    by_cases h1 : RstFormOk orig x.seg
                    · refine ⟨v, by simp [removeAnsweredRst, h1], ?_⟩
                      rcases List.mem_cons.mp hs with h2 | h2
                      · cases h2
                      · exact h2
                    · rcases List.mem_cons.mp ho0 with h2 | h2
                      · cases h2; exact absurd hrf0 h1
                      · rcases List.mem_cons.mp hs with h3 | h3
                        · cases h3
                        · obtain ⟨v', hv', hsyn'⟩ := ihv h3 ⟨o0, h2, hrf0⟩
                          exact ⟨.rst orig :: v', by simp [removeAnsweredRst, h1, hv'],
                            List.mem_cons_of_mem _ hsyn'⟩
                  | synAck =>
                    rcases List.mem_cons.mp ho0 with h2 | h2
                    · cases h2
                    · have hex_v : ∃ o', removeAnsweredRst x.seg v = some o' := by
                        clear ihv hs ho0
                        revert h2
                        induction v with
                        | nil => intro h2; cases h2
                        | cons u1 v1 ih1 =>
                          intro h2
                          cases u1 with
                          | rst o1 =>
                            by_cases h1 : RstFormOk o1 x.seg
                            · exact ⟨v1, by simp [removeAnsweredRst, h1]⟩
                            · rcases List.mem_cons.mp h2 with h3 | h3
                              · cases h3; exact absurd hrf0 h1
                              · obtain ⟨w, hw⟩ := ih1 h3; exact ⟨.rst o1 :: w, by simp [removeAnsweredRst, h1, hw]⟩
                          | ack n1 =>
                            rcases List.mem_cons.mp h2 with h3 | h3
                            · cases h3
                            · obtain ⟨w, hw⟩ := ih1 h3; exact ⟨.ack n1 :: w, by simp [removeAnsweredRst, hw]⟩
                          | ackData =>
                            rcases List.mem_cons.mp h2 with h3 | h3
                            · cases h3
                            · obtain ⟨w, hw⟩ := ih1 h3; exact ⟨.ackData :: w, by simp [removeAnsweredRst, hw]⟩
                          | synAck =>
                            rcases List.mem_cons.mp h2 with h3 | h3
                            · cases h3
                            · obtain ⟨w, hw⟩ := ih1 h3; exact ⟨.synAck :: w, by simp [removeAnsweredRst, hw]⟩
                      obtain ⟨v', hv'⟩ := hex_v
                      exact ⟨.synAck :: v', by simp [removeAnsweredRst, hv'], List.mem_cons_self⟩
                  | ack n0 =>
                    rcases List.mem_cons.mp ho0 with h2 | h2
                    · cases h2
                    · rcases List.mem_cons.mp hs with h3 | h3
                      · cases h3
                      · obtain ⟨v', hv', hsyn'⟩ := ihv h3 ⟨o0, h2, hrf0⟩
                        exact ⟨.ack n0 :: v', by simp [removeAnsweredRst, hv'], List.mem_cons_of_mem _ hsyn'⟩
                  | ackData =>
                    rcases List.mem_cons.mp ho0 with h2 | h2
                    · cases h2
                    · rcases List.mem_cons.mp hs with h3 | h3
                      · cases h3
                      · obtain ⟨v', hv', hsyn'⟩ := ihv h3 ⟨o0, h2, hrf0⟩
                        exact ⟨.ackData :: v', by simp [removeAnsweredRst, hv'], List.mem_cons_of_mem _ hsyn'⟩
              obtain ⟨o', ho'_eq, hsyn'⟩ := hrm_syn (owedReplies a p) (by rw [ho]; exact h) ⟨o, hom, hf⟩
              rw [ResetProgress.owedReplies_append]
              simp only [owedStep, hrst, ↓reduceIte, ho'_eq]
              exact hsyn'
            · right; right; left
              exact pendingAbort_sent_own p x hrst (fun o hom hf => hform ⟨o, hom, hf⟩)
          · rcases hcases with h3 | ⟨h3, h4⟩ | ⟨_, _, _, _, rc, rest', ho'⟩
            · exact absurd h3 hrst
            · rcases hnotsyn with h5 | h5
              · exact absurd h5 hrst
              · exact Bool.noConfusion (h5.symm.trans h3)
            · have e := ho.symm.trans ho'
              have hq : q = Reply.ack rc := (List.cons.inj e).1
              right; right; right
              have h2 := owed_sent (a := a) p x ho (Bool.eq_false_iff.mpr hrst)
              rw [h2, hq]
              exact List.mem_filter.2 ⟨hin (by rw [hq]; exact Reply.noConfusion), rfl⟩
  | received r =>
    have hend' : ended p = false := hend
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_received, hn.octets]; simp
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [ourSyns_received]; exact hn.syns
    · have hph : phase a p ≠ .synSent := by
        unfold phase established
        rw [hn.synAcked, hn.syns, hn.fin]
        simp only [Option.isSome_none, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          List.isEmpty_nil]
        split <;> simp
      rw [ResetProgress.owedReplies_append]
      unfold owedStep
      simp only
      rw [settleOwed_of_ourSyns_nil r _ hn.syns]
      intro hm
      split at hm
      · cases hm
      apply hn.noAckData
      split at hm
      · rename_i q hd
        unfold demandedReply at hd
        split at hm
        · simp only [List.mem_singleton] at hm
          subst hm
          split at hd <;> (try split at hd) <;> (try split at hd) <;> simp_all
        · rcases List.mem_append.1 hm with h | h
          · exact h
          · simp only [List.mem_singleton] at h
            subst h
            split at hd <;> (try split at hd) <;> (try split at hd) <;> simp_all
      · exact hm
    · intro hps
      by_cases haw' : awaitingRstClose p = true
      · obtain ⟨t, ht⟩ := haw haw'; cases ht
      by_cases hpa' : pendingAbort a p = true
      · obtain ⟨t, ht⟩ := hpa hpa'; cases ht
      by_cases hclr : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = true
      · left
        rw [ResetProgress.ended_append]
        simp only [Bool.or_eq_true, beq_iff_eq] at hclr
        rcases hclr with (h | h) | h <;> simp [ended, h]
      have hclrf : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = false :=
        Bool.eq_false_iff.mpr hclr
      rw [ResetProgress.owedReplies_append]
      unfold owedStep
      simp only [hclrf, Bool.false_eq_true, ↓reduceIte]
      rw [settleOwed_of_ourSyns_nil r _ hn.syns]
      cases hd : demandedReply a p r with
      | none =>
        simp only
        rw [peerSyn_received] at hps
        cases hps0 : peerSyn p with
        | some ps =>
          rcases hn.synAck (by rw [hps0]; rfl) with h | h | h | h
          · rw [hend'] at h; cases h
          · exact absurd h haw'
          · exact absurd h hpa'
          · right; right; right; exact h
        | none =>
          rw [hps0] at hps
          simp only at hps
          split at hps
          · rename_i hsp
            simp only [Bool.and_eq_true, beq_iff_eq] at hsp
            have hph : phase a p = .start := by
              unfold phase established
              rw [hps0, hn.syns]; simp
            simp [demandedReply, hsp.2, hph] at hd
          · cases hps
      | some q =>
        simp only
        split
        · right; left
          unfold awaitingRstClose
          rw [ResetProgress.lastRxTx_append]
          simp_all
        · right; right; right
          apply List.mem_append.2
          rw [peerSyn_received] at hps
          cases hps0 : peerSyn p with
          | some ps =>
            rcases hn.synAck (by rw [hps0]; rfl) with h | h | h | h
            · rw [hend'] at h; cases h
            · exact absurd h haw'
            · exact absurd h hpa'
            · left; exact h
          | none =>
            rw [hps0] at hps
            simp only at hps
            split at hps
            · rename_i hsp
              simp only [Bool.and_eq_true, beq_iff_eq] at hsp
              have hph : phase a p = .start := by
                unfold phase established
                rw [hps0, hn.syns]; simp
              simp [demandedReply, hsp.2, hph] at hd
              subst hd
              right; simp
            · cases hps
  | closed t c =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; simp [owedStep]
    · intro _; left; rw [ResetProgress.ended_append]; simp
  | cwndReduced t =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h
  | pathMtuReduced t n =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h
  | pathMtuConfirmed t n =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h
  | pathProbeRequested t y n =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · rw [Progress.ourSyns_quiet ⟨rfl, rfl⟩]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h
  | closeRequested t =>
    refine ⟨?_, hwnd', ?_, ?_, hsa', ?_, ?_⟩
    · rw [sentOctets_other _ _ _ rfl rfl]; exact hn.octets
    · rw [ourFinSeq_notSent _ _ rfl]; exact hn.fin
    · simp only [ourSyns, txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        Event.tx?, List.append_nil]; exact hn.syns
    · rw [ResetProgress.owedReplies_append]; exact hn.noAckData
    · intro hps
      rw [peerSyn_notReceived _ _ rfl] at hps
      rcases hn.synAck hps with h | h | h | h
      · rw [hend] at h; cases h
      · right; left; unfold awaitingRstClose at h ⊢; rw [ResetProgress.lastRxTx_append]; exact h
      · obtain ⟨t, ht⟩ := hpa h; cases ht
      · right; right; right; rw [ResetProgress.owedReplies_append]; exact h

/-! ## After this side picks its ISS -/

/-- Where SND.NXT, SND.UNA, this side's FIN and the retransmission queue
sit, as offsets from the ISS `s`, once `N` new data octets have gone out,
with SND.UNA at offset `U`; `V m v` holds of new data octet `m`, `v`. -/
structure HasIss (V : Nat → UInt8 → Prop) (a : Agreed) (p : List Event) (s : UInt32) (N U : Nat) : Prop where
  nxt : (sndState a p).nxt = s + UInt32.ofNat (1 + N + (ourFinSeq p).isSome.toNat)
  fin : ∀ f, ourFinSeq p = some f → f = s + UInt32.ofNat (1 + N)
  una : (sndState a p).una = s + UInt32.ofNat U
  uLe : U ≤ 1 + N + (ourFinSeq p).isSome.toNat
  span : 1 + N ≤ U + 2 ^ 30 + 2 ^ 16
  uZero : (sndState a p).synAcked = false → U = 0
  octets : ∀ h ∈ sentOctets a p, ∃ m kU, h.seq = s + UInt32.ofNat (1 + m) ∧ m < N ∧
    h.keepUntil = s + UInt32.ofNat kU ∧ 1 + m < kU ∧ kU ≤ 1 + N ∧ U < kU ∧ kU ≤ 1 + m + 65535 ∧
    V m h.value
  wnd : ∀ w, (sndState a p).wnd = some w → w.2.2 < 2 ^ 30

theorem any_false_find {O : List SentOctet} {y : UInt32} (h : O.any (fun h => h.seq == y) = false) :
    O.find? (fun h => h.seq == y) = none := by
  rw [List.find?_eq_none]
  intro x hx
  exact List.any_eq_false.1 h x hx

theorem find_some_any {O : List SentOctet} {y : UInt32} {g : SentOctet}
    (h : O.find? (fun h => h.seq == y) = some g) : O.any (fun h => h.seq == y) = true :=
  List.any_eq_true.2 ⟨g, List.mem_of_find?_eq_some h, by have := List.find?_some h; simpa using this⟩

/-- A segment that is not of the stream (an <RST>, a keep-alive) changes
none of the send variables, the queue or the FIN. -/
theorem hasIss_skip {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat} {x : Tx}
    (hi : HasIss V a p s N U)
    (hskip : (x.seg.header.flags.rst || keepAliveForm (sndState a p) x.seg) = true) :
    HasIss V a (p ++ [.sent x]) s (N + newOctets a p x.seg) U := by
  have hst : sndState a (p ++ [.sent x]) = sndState a p := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hskip]
  have hO : sentOctets a (p ++ [.sent x]) = sentOctets a p := by
    rw [sentOctets_sent]; simp [hskip]
  have hnew : newOctets a p x.seg = 0 := by
    have : streamSend a p x.seg = false := by
      unfold streamSend
      cases hr : x.seg.header.flags.rst <;> cases hk : keepAliveForm (sndState a p) x.seg <;> simp_all
    unfold newOctets
    simp [this]
  have hfin : ourFinSeq (p ++ [.sent x]) = ourFinSeq p := by
    rw [ourFinSeq_append]
    cases hf : ourFinSeq p with
    | some f => rfl
    | none =>
      simp only
      have : (x.seg.header.flags.fin && !x.seg.header.flags.rst) = false := by
        cases hr : x.seg.header.flags.rst
        · simp only [hr, Bool.false_or] at hskip
          simp only [keepAliveForm, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hskip
          simp [hskip.1.1.1.1.2]
        · simp
      simp [this]
  rw [hnew, Nat.add_zero]
  exact ⟨by rw [hst, hfin]; exact hi.nxt, by rw [hfin]; exact hi.fin, by rw [hst]; exact hi.una,
    by rw [hfin]; exact hi.uLe, hi.span, by rw [hst]; exact hi.uZero, by rw [hO]; exact hi.octets,
    by rw [hst]; exact hi.wnd⟩

/-- A segment of the stream, sent once ISS is `s`: SND.NXT moves past its
new data and its FIN, its new octets join the retransmission queue at the
offsets after the ones already sent, and retransmitted octets stay where
they were. -/
theorem hasIss_stream {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat} {x : Tx}
    (hi : HasIss V a p s N U) (hiss : (sndState a p).iss = some s)
    (hsa : (sndState a p).synAcked = true → (peerSyn p).isSome = true)
    (hok : SendOk net cfg a p x)
    (hrst : x.seg.header.flags.rst = false) (hka : keepAliveForm (sndState a p) x.seg = false)
    (hV : ∀ i < x.seg.data.length, sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
      V (N + newIndex a p x.seg i) (x.seg.data.getD i 0)) :
    HasIss V a (p ++ [.sent x]) s (N + newOctets a p x.seg) U := by
  have hrules := hok.2.1
  have hlen := data_le hok
  have hrules' := hrules
  unfold SendRules at hrules'
  obtain ⟨hseqok, -, -, hsyniss, -, -, hnonsyn, -, -, -, -, -, -, -, -, -, -, -, hdw, -⟩ := hrules'
  unfold SendSequenceOk at hseqok
  simp only [hka, Bool.false_eq_true, ↓reduceIte] at hseqok
  obtain ⟨hsynfin, hdata, hfinr⟩ := hseqok hrst
  have hskip : (x.seg.header.flags.rst || keepAliveForm (sndState a p) x.seg) = false := by simp [hrst, hka]
  have hss : streamSend a p x.seg = true := by simp [streamSend, hrst, hka]
  -- the send variables after the segment
  have hstnxt : (sndState a (p ++ [.sent x])).nxt =
      if lt32 (sndState a p).nxt (x.seg.firstDataSeq + UInt32.ofNat (x.seg.data.length + x.seg.header.flags.fin.toNat))
      then x.seg.firstDataSeq + UInt32.ofNat (x.seg.data.length + x.seg.header.flags.fin.toNat)
      else (sndState a p).nxt := by
    rw [ZeroWindow.sndState_append, ← seq_segLen]; unfold sndStep; simp [hrst, hka, hiss]
  have hstuna : (sndState a (p ++ [.sent x])).una = (sndState a p).una := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hka, hiss]
  have hstsa : (sndState a (p ++ [.sent x])).synAcked = (sndState a p).synAcked := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hka, hiss]
  have hstwnd : (sndState a (p ++ [.sent x])).wnd = (sndState a p).wnd := by
    rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hka, hiss]
  have hO' : sentOctets a (p ++ [.sent x]) = (List.range x.seg.data.length).foldl (octetStep x (match peerAckWindow a p with
        | none => false
        | some (ak, w) => (List.range x.seg.data.length).all
            (fun i => inRange32 ak w (x.seg.firstDataSeq + UInt32.ofNat i)))) (sentOctets a p) := by
    rw [sentOctets_sent, hskip]; rfl
  have hF : (ourFinSeq p).isSome.toNat ≤ 1 := by cases (ourFinSeq p).isSome <;> decide
  have hspan := hi.span
  have huLe := hi.uLe
  have hO : ∀ h ∈ sentOctets a p, ∃ m kU, h.seq = s + UInt32.ofNat (1 + m) ∧ m < N ∧ U < kU ∧
      kU ≤ 1 + m + 65535 := by
    intro h hh
    obtain ⟨m, kU, h1, h2, -, -, -, h3, h4, -⟩ := hi.octets h hh
    exact ⟨m, kU, h1, h2, h3, h4⟩
  generalize hlenv : x.seg.data.length = len at *
  generalize hbase : x.seg.firstDataSeq = base at *
  generalize hFv : (ourFinSeq p).isSome.toNat = F at *
  by_cases hl0 : len = 0
  · -- no data: only a FIN moves SND.NXT
    subst hl0
    have hnew0 : newOctets a p x.seg = 0 := by unfold newOctets; simp [hlenv]
    rw [hnew0, Nat.add_zero]
    have hO0 : sentOctets a (p ++ [.sent x]) = sentOctets a p := by rw [hO']; simp
    have hfb : x.seg.header.flags.fin.toNat ≤ 1 := by cases x.seg.header.flags.fin <;> decide
    have hrest : ∀ fs : Option UInt32, ourFinSeq (p ++ [.sent x]) = fs →
        (sndState a (p ++ [.sent x])).nxt = s + UInt32.ofNat (1 + N + fs.isSome.toNat) →
        (∀ f, fs = some f → f = s + UInt32.ofNat (1 + N)) → F ≤ fs.isSome.toNat →
        HasIss V a (p ++ [.sent x]) s N U := by
      intro fs hfs hn hf hF'
      refine ⟨by rw [hfs]; exact hn, by rw [hfs]; exact hf, by rw [hstuna]; exact hi.una, ?_, hspan,
        by rw [hstsa]; exact hi.uZero, by rw [hO0]; exact hi.octets, by rw [hstwnd]; exact hi.wnd⟩
      rw [hfs]
      omega
    cases hsyn : x.seg.header.flags.syn
    · -- not a SYN: SEG.SEQ is at most SND.NXT
      have hle := (hnonsyn hsyn hrst).2.2.1
      have hb : base = x.seg.header.seq := by rw [← hbase]; simp [Segment.firstDataSeq, hsyn]
      cases hfin : x.seg.header.flags.fin
      · refine hrest (ourFinSeq p) ?_ ?_ (fun f hf => hi.fin f hf) (by omega)
        · rw [ourFinSeq_append]; cases ourFinSeq p <;> simp [hfin]
        · rw [hstnxt, hfin, hb]
          simp only [Bool.toNat_false, Nat.add_zero]
          rw [show x.seg.header.seq + UInt32.ofNat 0 = x.seg.header.seq by simp, lt32_of_le32 hle, hi.nxt, hFv]
          rfl
      · have hfe := hfinr hfin
        have hfseq : finSeqOf x.seg = x.seg.header.seq := by
          rw [finSeqOf_eq _ hfin, hbase, hlenv, hb]; simp
        cases hfs : ourFinSeq p with
        | some f =>
          rw [hfs] at hfe
          simp only at hfe
          have hF1 : F = 1 := by rw [hfs] at hFv; simpa using hFv.symm
          refine hrest (some f) (by rw [ourFinSeq_append, hfs]) ?_ (fun f' hf' => by cases hf'; exact hi.fin f hfs)
            (by simp; omega)
          rw [hstnxt, hfin, hb, ← hfseq, hfe, hi.fin f hfs, hi.nxt, hFv, hF1, pos_add]
          simp only [Bool.toNat_true, Nat.zero_add, Option.isSome_some]
          rw [lt32_self]
          rfl
        | none =>
          rw [hfs] at hfe
          simp only at hfe
          have hF0 : F = 0 := by rw [hfs] at hFv; simpa using hFv.symm
          rw [hfseq] at hfe
          have heq : x.seg.header.seq = (sndState a p).nxt := le32_antisymm hle hfe
          refine hrest (some x.seg.header.seq) ?_ ?_ ?_ (by simp; omega)
          · rw [ourFinSeq_append, hfs]
            simp [hfin, hrst, hfseq]
          · rw [hstnxt, hfin, hb, heq, hi.nxt, hFv, hF0, pos_add]
            simp only [Bool.toNat_true, Nat.zero_add, Option.isSome_some, Nat.add_zero]
            rw [lt32_pos s (by omega) (by omega)]
            simp
          · intro f hf
            cases hf
            rw [heq, hi.nxt, hFv, hF0]; rfl
    · -- a SYN carries ISS and no FIN, and comes before this side's SYN is acknowledged
      have hfin := hsynfin hsyn
      have hseq := hsyniss hsyn s hiss
      have hU0 : U = 0 := hi.uZero (syn_not_synAcked hrules hsa hsyn)
      have hb : base = s + UInt32.ofNat 1 := by
        rw [← hbase]; simp [Segment.firstDataSeq, hsyn, hseq]
      refine hrest (ourFinSeq p) ?_ ?_ (fun f hf => hi.fin f hf) (by omega)
      · rw [ourFinSeq_append]; cases ourFinSeq p <;> simp [hfin]
      · rw [hstnxt, hfin, hb, hi.nxt, hFv]
        simp only [Bool.toNat_false, Nat.add_zero]
        rw [show s + UInt32.ofNat 1 + UInt32.ofNat 0 = s + UInt32.ofNat 1 by simp,
          lt32_pos_rev s (by omega) (by omega)]
        rfl
  · obtain ⟨k0, hb, hUk0, hk0K, hcl⟩ := classify (s := s) (base := base) hO (K := 1 + N + F)
      (by omega) huLe (by omega) hlen (by omega) (fun i hi' hany => by
        have h1 := (hdata i (by omega)).1
        rw [any_false_find hany] at h1
        simp only at h1
        rcases h1 with h1 | h1
        · rw [hiss] at h1; cases h1
        · rw [hi.nxt, hFv] at h1; exact h1)
    have hlpos : 0 < len := by omega
    have hfb : x.seg.header.flags.fin.toNat ≤ 1 := by cases x.seg.header.flags.fin <;> decide
    -- the octets of the segment before offset 1 + N + F were sent before; the rest are new
    have hP : ∀ i < len, (!sentBefore a p (base + UInt32.ofNat i)) = decide (1 + N + F - k0 ≤ i) := by
      intro i hi'
      unfold sentBefore
      rcases hcl i hi' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; simp only [Bool.not_true, false_eq_decide_iff, Nat.not_le]; omega
      · rw [h1]; simp only [Bool.not_false, true_eq_decide_iff]; omega
    have hnewc : newOctets a p x.seg = len - (1 + N + F - k0) := by
      unfold newOctets
      simp only [hss, ↓reduceIte]
      rw [hlenv, hbase]
      exact count_new hP len (Nat.le_refl _)
    have hidx : ∀ i ≤ len, newIndex a p x.seg i = i - (1 + N + F - k0) := by
      intro i hi'
      unfold newIndex
      rw [hbase]
      exact count_new hP i hi'
    rw [hnewc]
    -- after this side's FIN, no new data
    have hfinOld : F = 1 → k0 + len ≤ 1 + N := by
      intro hF1
      cases hfs : ourFinSeq p with
      | none => rw [hfs] at hFv; simp at hFv; omega
      | some f =>
        have hfeq := hi.fin f hfs
        by_contra hc
        have hi' : len - 1 < len := by omega
        rcases hcl (len - 1) hi' with ⟨_, h2⟩ | ⟨_, h2⟩
        · omega
        · have hl := (hdata (len - 1) hi').2 f hfs
          rw [hb, pos_add, hfeq, lt32_pos_rev s (by omega) (by omega)] at hl
          cases hl
    -- SND.NXT after the segment
    have hnxt' : (sndState a (p ++ [.sent x])).nxt =
        s + UInt32.ofNat (max (1 + N + F) (k0 + len + x.seg.header.flags.fin.toNat)) := by
      rw [hstnxt, hi.nxt, hFv, hb, pos_add]
      by_cases hc : 1 + N + F < k0 + len + x.seg.header.flags.fin.toNat
      · rw [lt32_pos s (by omega) (by omega)]
        split
        · congr 2; omega
        · rename_i hn; simp only [decide_eq_true_eq] at hn; omega
      · rw [lt32_pos_rev s (by omega) (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 2; omega
    -- the retransmission queue after the segment
    have hoct : ∀ h ∈ sentOctets a (p ++ [.sent x]), ∃ m kU, h.seq = s + UInt32.ofNat (1 + m) ∧
        m < N + (len - (1 + N + F - k0)) ∧ h.keepUntil = s + UInt32.ofNat kU ∧ 1 + m < kU ∧
        kU ≤ 1 + (N + (len - (1 + N + F - k0))) ∧ U < kU ∧ kU ≤ 1 + m + 65535 ∧ V m h.value := by
      intro h' hh'
      rw [hO'] at hh'
      rcases (octetStep_fold x _ (sentOctets a p) len).2 h' hh' with
        ⟨h, hO1, hs, hv, hk⟩ | ⟨i, hi', hs, hv, hk, hfresh⟩
      · obtain ⟨m, kU, hms, hmN, hkU, h1, h2, h3, h4, hV'⟩ := hi.octets h hO1
        rcases hk with hk | ⟨hk, hlt, i, hi', hiy⟩
        · exact ⟨m, kU, by rw [hs, hms], by omega, by rw [hk, hkU], h1, by omega, h3, h4, by rw [hv]; exact hV'⟩
        · rw [hbase, hlenv] at hk hlt
          rw [hbase] at hiy
          have hiy' : 1 + m = k0 + i := by
            rw [hms, hb, pos_add] at hiy
            rcases Nat.le_total (1 + m) (k0 + i) with h | h
            · exact pos_inj s hiy h (by omega)
            · exact (pos_inj s hiy.symm h (by omega)).symm
          have hlt' : kU < k0 + len := by
            rw [hkU, hb, pos_add] at hlt
            by_contra hc
            rw [lt32_pos_rev s (by omega) (by omega)] at hlt
            cases hlt
          refine ⟨m, k0 + len, by rw [hs, hms], by omega, by rw [hk, hb, pos_add], by omega, ?_, by omega,
            by omega, by rw [hv]; exact hV'⟩
          by_cases hF1 : F = 1
          · have := hfinOld hF1; omega
          · omega
      · rw [hbase, hlenv] at hk
        rw [hbase] at hs hfresh
        have hnew_i : 1 + N + F ≤ k0 + i := by
          rcases hcl i hi' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd hfresh (by rw [h1]; simp)
          · exact h2
        have hF0 : F = 0 := by
          by_contra hF1
          have := hfinOld (by omega)
          omega
        subst hF0
        have hVi := hV i hi' hfresh
        rw [hidx i (by omega)] at hVi
        refine ⟨N + (i - (1 + N + 0 - k0)), k0 + len, ?_, by omega, by rw [hk, hb, pos_add], by omega,
          by omega, by omega, by omega, by rw [hv]; exact hVi⟩
        rw [hs, hb, pos_add]
        congr 2; omega
    -- the new data lies in the peer's window
    have hspan' : 1 + (N + (len - (1 + N + F - k0))) ≤ U + 2 ^ 30 + 2 ^ 16 := by
      by_cases hz : len - (1 + N + F - k0) = 0
      · rw [hz]; omega
      · have hF0 : F = 0 := by
          by_contra hF1
          have := hfinOld (by omega)
          omega
        subst hF0
        have hlast : len - 1 < len := by omega
        have hnew_l : sentBefore a p (base + UInt32.ofNat (len - 1)) = false := by
          have := hP (len - 1) hlast
          rw [decide_eq_true (by omega)] at this
          simpa using this
        unfold DataWindowOk at hdw
        simp only [hka, Bool.false_eq_true, ↓reduceIte] at hdw
        have hw := hdw hrst (len - 1) (by rw [hlenv]; exact hlast)
        rw [hbase] at hw
        unfold peerAckWindow at hw
        cases hwnd : (sndState a p).wnd with
        | none =>
          rw [hwnd] at hw
          simp only [Option.map_none] at hw
          have hU0 : U = 0 := hi.uZero (syn_not_synAcked hrules hsa hw)
          have hseq := hsyniss hw s hiss
          have hk1 : k0 = 1 := by
            have : base = s + UInt32.ofNat 1 := by
              rw [← hbase]; unfold Segment.firstDataSeq; simp [hw, hseq]
            rw [hb] at this
            rcases Nat.le_total k0 1 with h | h
            · exact pos_inj s this h (by omega)
            · exact (pos_inj s this.symm h (by omega)).symm
          omega
        | some w =>
          rw [hwnd] at hw
          simp only [Option.map_some] at hw
          have hwlt := hi.wnd w hwnd
          rw [hi.una, hb, pos_add, sub_pos_le s (by omega) (by omega)] at hw
          rcases hw with hw | ⟨_, hw⟩ | ⟨hw, _⟩
          · omega
          · omega
          · rw [hb, pos_add] at hnew_l; rw [hnew_l] at hw; cases hw
    have huLe' : U ≤ 1 + (N + (len - (1 + N + F - k0))) + (ourFinSeq (p ++ [.sent x])).isSome.toNat := by
      rw [ourFinSeq_append]
      cases hfs : ourFinSeq p with
      | none => rw [hfs] at hFv; simp at hFv; omega
      | some f => rw [hfs] at hFv; simp at hFv; simp; omega
    -- SND.NXT and the FIN, by whether this side's FIN was already sent and whether this segment carries one
    cases hfs : ourFinSeq p with
    | none =>
      have hF0 : F = 0 := by rw [hfs] at hFv; simpa using hFv.symm
      subst hF0
      cases hfin : x.seg.header.flags.fin
      · have hfs' : ourFinSeq (p ++ [.sent x]) = none := by rw [ourFinSeq_append, hfs]; simp [hfin]
        refine ⟨?_, by rw [hfs']; simp, by rw [hstuna]; exact hi.una, huLe', hspan',
          by rw [hstsa]; exact hi.uZero, hoct, by rw [hstwnd]; exact hi.wnd⟩
        rw [hnxt', hfs', hfin]
        congr 2; simp; omega
      · have hle := hfinr hfin
        rw [hfs] at hle
        simp only at hle
        rw [finSeqOf_eq _ hfin, hbase, hlenv, hi.nxt, hFv, hb, pos_add] at hle
        have hge : 1 + N + 0 ≤ k0 + len := by
          by_contra hc
          rw [le32_pos_rev s (by omega) (by omega)] at hle
          cases hle
        have hfs' : ourFinSeq (p ++ [.sent x]) = some (s + UInt32.ofNat (k0 + len)) := by
          rw [ourFinSeq_append, hfs]
          simp only [hfin, hrst, Bool.not_false, Bool.and_self, ↓reduceIte]
          rw [finSeqOf_eq _ hfin, hbase, hlenv, hb, pos_add]
        refine ⟨?_, ?_, by rw [hstuna]; exact hi.una, huLe', hspan',
          by rw [hstsa]; exact hi.uZero, hoct, by rw [hstwnd]; exact hi.wnd⟩
        · rw [hnxt', hfs', hfin]
          congr 2; simp; omega
        · intro f hf
          rw [hfs'] at hf
          cases hf
          congr 2; omega
    | some f =>
      have hF1 : F = 1 := by rw [hfs] at hFv; simpa using hFv.symm
      subst hF1
      have hold := hfinOld rfl
      have hfs' : ourFinSeq (p ++ [.sent x]) = some f := by rw [ourFinSeq_append, hfs]
      have hfeq := hi.fin f hfs
      have hz : len - (1 + N + 1 - k0) = 0 := by omega
      rw [hz, Nat.add_zero]
      rw [hz, Nat.add_zero] at hoct hspan' huLe'
      refine ⟨?_, by rw [hfs']; intro f' hf'; cases hf'; exact hfeq, by rw [hstuna]; exact hi.una,
        huLe', hspan', by rw [hstsa]; exact hi.uZero, hoct, by rw [hstwnd]; exact hi.wnd⟩
      rw [hnxt', hfs']
      cases hfin : x.seg.header.flags.fin
      · simp only [Option.isSome_some, Bool.toNat_true, Bool.toNat_false]
        congr 2; omega
      · have hfe := hfinr hfin
        rw [hfs] at hfe
        simp only at hfe
        rw [finSeqOf_eq _ hfin, hbase, hlenv, hfeq, hb, pos_add] at hfe
        have : k0 + len = 1 + N := by
          rcases Nat.le_total (k0 + len) (1 + N) with h | h
          · exact pos_inj s hfe h (by omega)
          · exact (pos_inj s hfe.symm h (by omega)).symm
        simp only [Option.isSome_some, Bool.toNat_true]
        congr 2; omega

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
  have hstwnd : ∀ w, (sndState a (p ++ [.received r])).wnd = some w → w.2.2 < 2 ^ 30 := by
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
      exact peerWindow_lt r.seg hsh
    · rw [h] at hw
      rw [← Option.some.inj hw]
      exact peerWindow_lt r.seg (Nat.zero_le maxShift)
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

/-! ## The outstanding span

Along every log whose entries meet `EventOk`, SND.NXT - SND.UNA is at most
the largest scaled peer window, 65535 · 2^14, plus one position for an
initial SYN or a zero-window probe and one for the FIN
(`sndFlight_le_window_max_of_eventOk`), so below 2^31
(`sndFlight_lt_half_of_eventOk`). Every retained octet of the retransmission
queue keeps its `keepUntil` within 65535 of its own sequence number and
within that span past SND.UNA (`sentOctets_held_of_eventOk`). -/

section Outstanding

set_option linter.unusedSimpArgs false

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

private theorem u32_add_assoc (a b c : UInt32) : a + b + c = a + (b + c) := by
  apply u32_eq_of_toNat_eq
  rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_add_toNat]
  omega

private theorem u32_add_sub_assoc (a b c : UInt32) : a + b - c = (a - c) + b := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat, u32_add_toNat, u32_sub_toNat]
  omega

private theorem u32_add_sub_add_right (a b c : UInt32) : (a + c) - (b + c) = a - b := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat, u32_add_toNat, u32_sub_toNat]
  omega

private theorem u32_add_zero (a : UInt32) : a + 0 = a := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  rw [u32_add_toNat]; show (a.toNat + 0) % 4294967296 = a.toNat; omega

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

private theorem sentOctets_snoc (a : Agreed) (p : List Event) (e : Event) :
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

/-- Inductive invariant on `(sndState a p, sentOctets a p)` over any trace `p`
whose events all satisfy `EventOk`. -/
private def SndOctetsInv (a : Agreed) (p : List Event) : Prop :=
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

private theorem owedReplies_snoc (a : Agreed) (p : List Event) (e : Event) :
    owedReplies a (p ++ [e]) = owedStep a (owedReplies a p) (p, e) := by
  unfold owedReplies
  rw [Progress.withPrefix_append, List.foldl_append]; rfl

private theorem ended_snoc (p : List Event) (e : Event) :
    ended (p ++ [e]) = (ended p || match e with
      | .closed _ _ => true
      | .received r => r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen
      | .sent _ => awaitingRstClose p
      | _ => false) := by
  unfold ended
  rw [Progress.withPrefix_append, List.any_append]
  cases e <;> simp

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
    · simp only [ha, ↓reduceIte] at hao
      by_cases hrf : r.seg.header.flags.rst = true
      · simp only [hrf, ↓reduceIte] at hao; rw [hact] at hao; cases hao
      · simp only [hrf, ↓reduceIte] at hao
        by_cases hsy : r.seg.header.flags.syn = true
        · exact hsy
        · simp only [hsy, ↓reduceIte] at hao; rw [hact] at hao; cases hao
  · rw [hph0] at hao
    simp only [show (Phase.synSent != Phase.start) = true from rfl, Bool.true_and] at hao
    split at hao
    · rw [hact] at hao; cases hao
    · split at hao
      · rw [hact] at hao; split at hao <;> cases hao
      · split at hao
        · rw [hact] at hao; split at hao <;> cases hao
        · split at hao
          · rename_i hsy; exact hsy
          · rw [hact] at hao; cases hao

private theorem sndOctetsInv_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (hevs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) :
    SndOctetsInv a p := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => Or.inl ⟨rfl, fun _ h => by cases h⟩⟩,
      (fun _ h => by cases h), (fun h => by cases h),
      (fun _ h => by simp [ourFinSeq, txs] at h), (fun _ _ _ h => by cases h), (fun h => by cases h)⟩
  | append_singleton pre ev ih =>
    have hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe hpe =>
      hevs pe (by rw [Progress.withPrefix_append]; exact List.mem_append_left _ hpe)
    have hev_ok : EventOk net cfg a (pre, ev) :=
      hevs (pre, ev) (by rw [Progress.withPrefix_append]; exact List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hnone, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩ := ih hpre_evs
    set st := sndState a pre
    set st' := sndState a (pre ++ [ev])
    have hst'_eq : st' = sndStep a st (pre, ev) := ZeroWindow.sndState_append a pre ev
    have hfin'_eq := ourFinSeq_append pre ev
    have hnoop : ∀ (e0 : Event),
        (∀ t, e0 ≠ .sent t) → (∀ r, e0 ≠ .received r) →
        sndState a (pre ++ [e0]) = st →
        ourFinSeq (pre ++ [e0]) = ourFinSeq pre →
        EventOk net cfg a (pre, e0) →
        SndOctetsInv a (pre ++ [e0]) := by
      intro e0 hns hnr hst_id hfin_id hev0
      have hso_id : sentOctets a (pre ++ [e0]) = sentOctets a pre := by
        rw [sentOctets_snoc]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => rfl
      have hps_id : peerSyn (pre ++ [e0]) = peerSyn pre := by
        unfold peerSyn rxs; rw [List.filterMap_append]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => simp [Event.rx?]
      have hos_id : ourSyns (pre ++ [e0]) = ourSyns pre := by
        unfold ourSyns txs; rw [List.filterMap_append]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => simp [Event.tx?]
      unfold SndOctetsInv; dsimp only
      rw [hst_id, hso_id, hps_id, hfin_id, hos_id]
      refine ⟨fun hni => ?_, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnone hni
      refine ⟨a1, a2, a3, a4, a5, fun hend' hpa' => ?_⟩
      have how_or : (∃ t c, e0 = .closed t c) ∨ owedReplies a (pre ++ [e0]) = owedReplies a pre := by
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | closed t c => exact Or.inl ⟨t, c, rfl⟩
        | _ => right; rw [owedReplies_snoc]; rfl
      rcases how_or with ⟨t, c, rfl⟩ | how_id
      · rw [ended_snoc] at hend'; simp at hend'
      · have hpa_pre : pendingAbort a pre = false := by
          by_contra hc
          have ⟨_, hcl⟩ := hev0.2.2.2.1 (Bool.eq_true_of_not_eq_false hc)
          dsimp only at hcl
          rw [hcl, ended_snoc] at hend'; simp at hend'
        have ha6 := a6 hev0.2.1 hpa_pre
        have hrc_f : awaitingRstClose pre = false := by
          by_contra hc
          have ⟨t, htx⟩ := hev0.2.2.1 (Bool.eq_true_of_not_eq_false hc)
          exact hns t htx
        rw [how_id]
        rcases ha6 with h1 | ⟨h2, _⟩ | h3
        · exact Or.inl h1
        · rw [hrc_f] at h2; cases h2
        · exact Or.inr (Or.inr h3)
    cases ev with
    | cwndReduced _ | closeRequested _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closed _ _ =>
      exact hnoop _ (fun _ h => by cases h) (fun _ h => by cases h) hst'_eq
        (by rw [hfin'_eq]; cases ourFinSeq pre <;> rfl) hev_ok
    | received r =>
      have hfin_id : ourFinSeq (pre ++ [.received r]) = ourFinSeq pre := by
        rw [hfin'_eq]; cases ourFinSeq pre <;> rfl
      have hps_mono : (peerSyn pre).isSome = true → (peerSyn (pre ++ [.received r])).isSome = true := by
        intro h
        unfold peerSyn rxs at h ⊢
        rw [List.filterMap_append, List.find?_append]
        cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
        | none => rw [h0] at h; cases h
        | some _ => simp
      have hso_eq := sentOctets_snoc a pre (.received r)
      have hsh_le : sndShiftNow a pre ≤ 14 := sndShift_le pre hpre_evs
      have hpw_le : peerWindow r.seg (sndShiftNow a pre) ≤ 1073725440 :=
        peerWindow_le_of_shift_le r.seg (sndShiftNow a pre) hsh_le
      have hpw0_le : peerWindow r.seg 0 ≤ 1073725440 :=
        peerWindow_le_of_shift_le r.seg 0 (by omega)
      -- Analyze `sndStep` on `.received r`
      by_cases hcond1 : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [sndStep, hcond1, ↓reduceIte] at hst'_eq
        have hiss_some : st.iss.isSome = true := by
          simp only [Bool.and_eq_true] at hcond1; exact hcond1.2
        obtain ⟨iss, hiss⟩ := Option.isSome_iff_exists.mp hiss_some
        obtain ⟨hnxt_le, hheld⟩ := hsome hiss_some
        have hst'_iss : st'.iss = some iss := by rw [hst'_eq, hiss]
        have hst'_nxt : st'.nxt = st.nxt := by rw [hst'_eq]
        have hst'_iss_some : st'.iss.isSome = true := by rw [hst'_iss]; rfl
        have hps_on_ack : (r.d.action == .process && r.seg.header.flags.ack) = true →
            (peerSyn (pre ++ [.received r])).isSome = true := by
          intro hpa
          by_cases hps0 : (peerSyn pre).isSome = true
          · exact hps_mono hps0
          · have hact : r.d.action = .process := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hpa; exact hpa.1
            have hr_syn : r.seg.isSyn = true := isSyn_of_process_of_peerSyn_none hev_ok hps0 hact
            unfold peerSyn rxs
            rw [List.filterMap_append, List.find?_append]
            cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
            | some _ => simp
            | none => simp [Event.rx?, hr_syn, hact]
        let ak := r.seg.header.ack
        let adv := lt32 st.una ak && le32 ak st.nxt
        have hst'_una : st'.una = if adv then ak else st.una := by rw [hst'_eq]
        unfold SndOctetsInv
        rw [show sndState a (pre ++ [.received r]) = st' from rfl, hfin_id]
        refine ⟨(fun h => by rw [hst'_iss] at h; cases h), ?_, ?_, ?_, ?_, ?_⟩
        · intro iss' hiss'
          obtain rfl := Option.some.inj (hiss'.symm.trans hst'_iss)
          refine ⟨fun hnsa => ?_, fun hnw => ?_⟩
          · have hnsa0 : st.synAcked = false := by
              rw [hst'_eq] at hnsa; simp only [Bool.or_eq_false_iff] at hnsa; exact hnsa.1
            have huna0 : st.una = iss' := ((hiss_eq iss' hiss).1 hnsa0).1
            have hpos0 : 1 ≤ (st.nxt - st.una).toNat := ((hiss_eq iss' hiss).1 hnsa0).2
            have hnadv : adv = false := by
              rw [hst'_eq] at hnsa; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnsa
              rcases hnsa.2 with h1 | h2
              · exfalso; simp [hiss, huna0] at h1
              · exact Bool.and_eq_false_iff.mpr h2
            rw [hst'_una, hst'_nxt, hnadv]; exact ⟨huna0, hpos0⟩
          · have hnw0 : st.wnd = none := by
              rw [hst'_eq] at hnw; dsimp only at hnw; split_ifs at hnw
              exact hnw
            have hnadv : adv = false := by
              by_contra hadv
              have hadv_t : adv = true := Bool.eq_true_of_not_eq_false hadv
              have h1 : (le32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true := by
                simp only [adv, ak, Bool.and_eq_true, lt32_iff, le32_iff] at hadv_t ⊢
                exact ⟨hadv_t.1.2, hadv_t.2⟩
              rw [hst'_eq] at hnw; dsimp only at hnw
              simp only [h1, hnw0, Bool.or_true, Bool.and_true, ↓reduceIte] at hnw
              cases hnw
            rw [hst'_una, hnadv]; exact (hiss_eq iss' hiss).2 hnw0
        · intro _
          exact hps_on_ack (Bool.and_eq_true _ _ |>.mp hcond1).1
        · intro f hf
          exact ⟨hst'_iss_some, hst'_nxt.trans (hfin_nxt f hf).2.1, hps_mono (hfin_nxt f hf).2.2⟩
        · intro w1 w2 w hw
          rw [hst'_eq] at hw; dsimp only at hw; split_ifs at hw
          · simp only [Option.some.injEq, Prod.mk.injEq] at hw; rw [← hw.2.2]; exact hpw_le
          · exact hwnd_le w1 w2 w hw
        · intro _
          by_cases hadv : adv = true
          · have huna_eq : st'.una = ak := by rw [hst'_una, hadv]; rfl
            have hlt_ak : lt32 st.una ak = true := (Bool.and_eq_true _ _ |>.mp hadv).1
            have hle_ak : le32 ak st.nxt = true := (Bool.and_eq_true _ _ |>.mp hadv).2
            have hak_lt := (lt32_iff st.una ak).mp hlt_ak
            have hnxt_split := u32_sub_add_split st.una ak st.nxt
            have hnxt_ak_lt := (le32_iff ak st.nxt).mp hle_ak
            have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
              cases h0 : (ourFinSeq pre).isSome <;> simp [h0] at hnxt_le <;> omega
            have hnxt'_le : (st'.nxt - st'.una).toNat < (st.nxt - st.una).toNat := by
              rw [hst'_nxt, huna_eq]; omega
            refine ⟨by omega, fun h hh => ?_⟩
            dsimp only at hso_eq
            rw [hso_eq, show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl,
              huna_eq, hlt_ak] at hh
            simp only [↓reduceIte, List.mem_filter, Bool.not_eq_true'] at hh
            obtain ⟨h1, h2, h3, h4⟩ := hheld h hh.1
            have hnot_le : ¬ (ak - h.keepUntil).toNat < 2147483648 := by
              intro hc; have := (le32_iff h.keepUntil ak).mpr hc; rw [hh.2] at this; cases this
            have hlt_ka : (ak - h.keepUntil).toNat < 4294967296 := (ak - h.keepUntil).toBitVec.isLt
            have hlt_ku : (h.keepUntil - ak).toNat < 4294967296 := (h.keepUntil - ak).toBitVec.isLt
            have hsplit_h := u32_sub_add_split st.una h.keepUntil ak
            have hka_gt : (ak - st.una).toNat < (h.keepUntil - st.una).toNat := by
              have hku_lt : (h.keepUntil - st.una).toNat < 2147483648 := by omega
              have hdiff := u32_sub_add_split st.una ak h.keepUntil
              by_contra hle_ku
              have hsub_eq : (ak - h.keepUntil).toNat = (ak - st.una).toNat - (h.keepUntil - st.una).toNat := by omega
              omega
            have hdiff2 := u32_sub_add_split st.una ak h.keepUntil
            have hku_ak : (h.keepUntil - ak).toNat = (h.keepUntil - st.una).toNat - (ak - st.una).toNat := by omega
            rw [hst'_nxt, huna_eq]
            exact ⟨h1, h2, by omega, by omega⟩
          · have hadv_f : adv = false := Bool.eq_false_iff.mpr hadv
            have huna_eq : st'.una = st.una := by rw [hst'_una, hadv_f]; rfl
            have hlt_f : lt32 st.una st'.una = false := by rw [huna_eq]; exact lt32_self st.una
            dsimp only at hso_eq
            rw [hso_eq, show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl, hlt_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hst'_nxt, huna_eq]
            exact ⟨hnxt_le, hheld⟩
      · simp only [sndStep, hcond1, Bool.false_eq_true, ↓reduceIte] at hst'_eq
        have hso_id : sentOctets a (pre ++ [.received r]) = sentOctets a pre := by
          dsimp only at hso_eq; rw [hso_eq]
          have huna_eq : st'.una = st.una := by
            rw [hst'_eq]; split <;> rfl
          have hlt_f : lt32 st.una st'.una = false := by rw [huna_eq]; exact lt32_self st.una
          simp only [show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl,
            hlt_f, Bool.false_eq_true, ↓reduceIte]
        have hst'_iss : st'.iss = st.iss := by rw [hst'_eq]; split <;> rfl
        have hst'_una : st'.una = st.una := by rw [hst'_eq]; split <;> rfl
        have hst'_nxt : st'.nxt = st.nxt := by rw [hst'_eq]; split <;> rfl
        have hst'_sa : st'.synAcked = st.synAcked := by rw [hst'_eq]; split <;> rfl
        have hos_id : ourSyns (pre ++ [.received r]) = ourSyns pre := by
          unfold ourSyns txs; rw [List.filterMap_append]; simp [Event.tx?]
        unfold SndOctetsInv
        dsimp only
        rw [show sndState a (pre ++ [.received r]) = st' from rfl, hso_id, hfin_id, hst'_iss, hst'_una, hst'_nxt, hst'_sa]
        refine ⟨?_, ?_, fun h => hps_mono (hsyn_ps h),
          fun f hf => ⟨(hfin_nxt f hf).1, (hfin_nxt f hf).2.1, hps_mono (hfin_nxt f hf).2.2⟩, ?_, hsome⟩
        · intro hni
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnone hni
          refine ⟨h1, h2, ?_, h4, by rw [hos_id]; exact h5, fun hend' hpa' => ?_⟩
          · rw [hst'_eq]; simp [hni, h3]
          · have hpa_pre : pendingAbort a pre = false := by
              by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
            have hrc_pre : awaitingRstClose pre = false := by
              by_contra hc; have ⟨_, htx⟩ := hev_ok.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases htx
            have hend_step : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = false := by
              rw [ended_snoc] at hend'; cases h : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen)
              · rfl
              · simp [h] at hend'
            have how' : owedReplies a (pre ++ [.received r]) =
                match demandedReply a pre r with
                | some rep => if r.d.action == .rstClose then [rep] else owedReplies a pre ++ [rep]
                | none => owedReplies a pre := by
              rw [owedReplies_snoc]; unfold TcpProtoSpec.owedStep; dsimp only
              rw [settleOwed_of_ourSyns_nil r _ h5]; simp [hend_step]; rfl
            rcases h6 hev_ok.2.1 hpa_pre with ⟨hps0, hall_rst⟩ | ⟨hrc0, _⟩ | ⟨rsts, tail, hall_rst, how0⟩
            · by_cases hact : r.d.action = .process
              · have hsyn_r := isSyn_of_process_of_peerSyn_none hev_ok (by rw [hps0]; simp) hact
                have hph0 : phase a pre = .start := by
                  unfold phase established
                  have hps_f : (peerSyn pre).isSome = false := hps0
                  simp [hps_f, h5]
                have hdem : demandedReply a pre r = some .synAck := by
                  unfold demandedReply; rw [hact, hph0]
                have hnr : (r.d.action == .rstClose) = false := by rw [hact]; rfl
                right; right; refine ⟨owedReplies a pre, [], hall_rst, ?_⟩
                rw [how', hdem, hnr]; rfl
              · have hps_same : (peerSyn (pre ++ [.received r])).isSome = false := by
                  unfold peerSyn rxs at hps0 ⊢
                  rw [List.filterMap_append, List.find?_append]
                  cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
                  | some _ => rw [h0] at hps0; cases hps0
                  | none =>
                    have hne : (r.d.action == .process) = false := beq_false_of_ne hact
                    simp [Event.rx?, hne]
                have hact_or : r.d.action = .dropSilent ∨ r.d.action = .replyRst := by
                  have hph0 : phase a pre = .start := by unfold phase established; simp [hps0, h5]
                  have hro := hev_ok.2.2.2.2.2.2
                  have h1 := hro.2.2.2.2.2.2.2.1
                  by_cases hd : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
                  · simp only [hd, ↓reduceIte] at h1; exact Or.inl h1
                  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h1
                    unfold ActionOk at h1
                    rw [hph0] at h1
                    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1
                    split_ifs at h1
                    · exact Or.inl h1
                    · exact Or.inr h1
                    · exact Or.inl h1
                    · rcases h1 with hp | ⟨_, hrr⟩
                      · exact False.elim (hact hp)
                      · exact Or.inr hrr
                    · exact Or.inl h1
                left; refine ⟨hps_same, fun q hq => ?_⟩
                rcases hact_or with hds | hrr
                · have hdem : demandedReply a pre r = none := by unfold demandedReply; rw [hds]
                  rw [how', hdem] at hq
                  exact hall_rst q hq
                · have hdem : demandedReply a pre r = some (.rst r.seg) := by unfold demandedReply; rw [hrr]
                  have hnr : (r.d.action == .rstClose) = false := by rw [hrr]; rfl
                  rw [how', hdem, hnr] at hq
                  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq0 | rfl
                  · exact hall_rst q hq0
                  · exact ⟨r.seg, rfl⟩
            · rw [hrc_pre] at hrc0; cases hrc0
            · rw [how', how0]
              cases hdem : demandedReply a pre r with
              | none => right; right; exact ⟨rsts, tail, hall_rst, rfl⟩
              | some rep =>
                by_cases hrc : (r.d.action == .rstClose) = true
                · right; left
                  have hrc_eq : r.d.action = .rstClose := beq_iff_eq.mp hrc
                  have hrep_eq : rep = .rst r.seg := by
                    unfold demandedReply at hdem; rw [hrc_eq] at hdem; exact (Option.some.inj hdem).symm
                  refine ⟨?_, r.seg, by simp [hrc, hrep_eq]⟩
                  unfold awaitingRstClose lastRxTx
                  rw [List.filter_append]
                  simp [hrc_eq]
                · right; right; exact ⟨rsts, tail ++ [rep], hall_rst, by simp [hrc, List.append_assoc]⟩
        · intro iss hiss
          refine ⟨(hiss_eq iss hiss).1, fun hnw => (hiss_eq iss hiss).2 ?_⟩
          rw [hst'_eq] at hnw; split at hnw
          · cases hnw
          · exact hnw
        · intro w1 w2 w hw
          rw [hst'_eq] at hw; split at hw
          · simp only [Option.some.injEq, Prod.mk.injEq] at hw; rw [← hw.2.2]; exact hpw0_le
          · exact hwnd_le w1 w2 w hw
    | sent t =>
      have hps_id : peerSyn (pre ++ [.sent t]) = peerSyn pre := by
        unfold peerSyn rxs; rw [List.filterMap_append]; simp [Event.rx?]
      have hso_eq := sentOctets_snoc a pre (.sent t)
      have hsok := hev_ok.2.2.2.2.2.2
      have hsr := hsok.2.1
      have hdlen : t.seg.data.length ≤ 65535 := data_le hsok
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
      · have hst_id : st' = st := by rw [hst'_eq]; simp [sndStep, hskip]
        have hso_id : sentOctets a (pre ++ [.sent t]) = sentOctets a pre := by
          rw [hso_eq]; simp [show sndState a pre = st from rfl, hskip]
        have hfin_id : ourFinSeq (pre ++ [.sent t]) = ourFinSeq pre := by
          rw [hfin'_eq]
          cases hof : ourFinSeq pre with
          | some f => rfl
          | none =>
            rcases Bool.or_eq_true _ _ |>.mp hskip with hrst | hka
            · simp [hrst]
            · unfold keepAliveForm at hka
              have hnf : t.seg.header.flags.fin = false := by
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hka
                exact hka.1.1.1.1.2
              simp [hnf]
        unfold SndOctetsInv; dsimp only
        rw [show sndState a (pre ++ [.sent t]) = st from hst_id, hso_id, hps_id, hfin_id]
        refine ⟨fun hni => ?_, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnone hni
        have hrst_t : t.seg.header.flags.rst = true := by
          rcases Bool.or_eq_true _ _ |>.mp hskip with hr | hka
          · exact hr
          · unfold keepAliveForm at hka; rw [a2] at hka; simp at hka
        have hsyn_f : t.seg.header.flags.syn = false := by
          have hor := hsr.2.2.1
          cases how0 : owedReplies a pre with
          | nil => rw [how0] at hor; exact (hor hrst_t).2.2.2
          | cons rep rest =>
            rw [how0] at hor
            rcases hor with hrep | hab
            · cases rep with
              | ack _ => unfold TcpProtoSpec.ReplyOk at hrep; exact hrep.2.1
              | ackData => unfold TcpProtoSpec.ReplyOk at hrep; exact hrep.2.1
              | synAck => unfold TcpProtoSpec.ReplyOk at hrep; rw [hrst_t] at hrep; cases hrep.2.2.1
              | rst o => exact hrep.2.2.2.2.1
            · rcases hab with ⟨_, hany⟩ | hab2
              · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hany
                cases q with
                | rst orig => simp only [decide_eq_true_eq] at hq; exact hq.2.2.2.2.1
                | ack _ | ackData | synAck => simp at hq
              · exact hab2.2.2.2.2
        have hos_id : ourSyns (pre ++ [.sent t]) = [] := by
          unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
          have : ourSyns pre = [] := a5
          unfold ourSyns txs at this
          rw [this]; simp [Event.tx?, Segment.isSyn, hsyn_f]
        refine ⟨a1, a2, a3, a4, hos_id, fun hend' hpa' => ?_⟩
        have hpa_pre : pendingAbort a pre = false := by
          by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
        have hany_rst : (owedReplies a pre).any (fun q =>
            match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
          unfold pendingAbort at hpa'
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
              List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hpa'
          simp only [List.dropLast_singleton, List.append_nil, hrst_t, Bool.true_and,
            Bool.not_eq_false'] at hpa'
          exact hpa'
        have hrem_mem : ∀ (xs : List Reply),
            xs.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true →
            ∃ o', removeAnsweredRst t.seg xs = some o' ∧ ∀ q ∈ o', q ∈ xs := by
          intro xs
          induction xs with
          | nil => intro h; simp at h
          | cons hd tl ih_r =>
            intro h
            cases hd with
            | rst orig =>
              unfold removeAnsweredRst
              by_cases hok : RstFormOk orig t.seg
              · exact ⟨tl, by simp [hok], fun q hq => List.mem_cons_of_mem _ hq⟩
              · simp only [hok, ↓reduceIte]
                have htl : tl.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
                  simp only [List.any_cons, decide_eq_false hok, Bool.false_or] at h; exact h
                obtain ⟨o', ho', hsub⟩ := ih_r htl
                exact ⟨.rst orig :: o', by rw [ho']; rfl, fun q hq => by
                  rcases List.mem_cons.mp hq with rfl | hq'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub q hq')⟩
            | ack _ | ackData | synAck =>
              unfold removeAnsweredRst
              have htl : tl.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
                simp only [List.any_cons, Bool.false_or] at h; exact h
              obtain ⟨o', ho', hsub⟩ := ih_r htl
              exact ⟨_ :: o', by rw [ho']; rfl, fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub q hq')⟩
        obtain ⟨o', ho', hsub⟩ := hrem_mem (owedReplies a pre) hany_rst
        have how'_eq : owedReplies a (pre ++ [.sent t]) = o' := by
          rw [owedReplies_snoc]; unfold TcpProtoSpec.owedStep
          cases h0 : owedReplies a pre with
          | nil => rw [h0] at hany_rst; simp at hany_rst
          | cons r rest =>
            rw [h0] at ho'
            cases hr_ack : r.isAck <;> simp [hr_ack, hrst_t, ho']
        rcases a6 hev_ok.2.1 hpa_pre with ⟨hps0, hall_rst⟩ | ⟨hrc0, o, how0⟩ | ⟨rsts, tail, hall_rst, how0⟩
        · left; exact ⟨hps0, fun q hq => hall_rst q (hsub q (how'_eq ▸ hq))⟩
        · rw [ended_snoc, hrc0] at hend'; simp at hend'
        · right; right
          have hrem_split : ∀ (rs : List Reply),
              (∀ q ∈ rs, ∃ o, q = .rst o) →
              ∀ o0, removeAnsweredRst t.seg (rs ++ .synAck :: tail) = some o0 →
              ∃ rs' tail', (∀ q ∈ rs', ∃ o, q = .rst o) ∧ o0 = rs' ++ .synAck :: tail' := by
            intro rs
            induction rs with
            | nil =>
              intro _ o0 h0
              simp only [List.nil_append, removeAnsweredRst] at h0
              cases h1 : removeAnsweredRst t.seg tail with
              | none => rw [h1] at h0; cases h0
              | some tl' =>
                rw [h1] at h0; cases h0
                exact ⟨[], tl', (fun _ h => by cases h), rfl⟩
            | cons hd tl ih_rs =>
              intro hall o0 h0
              obtain ⟨orig, rfl⟩ := hall hd List.mem_cons_self
              have hall_tl : ∀ q ∈ tl, ∃ o, q = .rst o := fun q hq => hall q (List.mem_cons_of_mem _ hq)
              simp only [List.cons_append, removeAnsweredRst] at h0
              by_cases hok : RstFormOk orig t.seg
              · simp only [hok, ↓reduceIte, Option.some.injEq] at h0
                exact ⟨tl, tail, hall_tl, h0.symm⟩
              · simp only [hok, ↓reduceIte] at h0
                cases h1 : removeAnsweredRst t.seg (tl ++ .synAck :: tail) with
                | none => rw [h1] at h0; cases h0
                | some o1 =>
                  rw [h1] at h0; cases h0
                  obtain ⟨rs', tail', hall', heq'⟩ := ih_rs hall_tl o1 h1
                  refine ⟨.rst orig :: rs', tail', ?_, by simp [heq']⟩
                  intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
                  · exact ⟨orig, rfl⟩
                  · exact hall' q hq'
          rw [how0] at ho'
          obtain ⟨rs', tail', hall', heq'⟩ := hrem_split rsts hall_rst o' ho'
          exact ⟨rs', tail', hall', how'_eq.trans heq'⟩
      · have hskip_f : (t.seg.header.flags.rst || keepAliveForm st t.seg) = false :=
          Bool.eq_false_iff.mpr hskip
        have hrst_f : t.seg.header.flags.rst = false := (Bool.or_eq_false_iff.mp hskip_f).1
        have hka_f : keepAliveForm st t.seg = false := (Bool.or_eq_false_iff.mp hskip_f).2
        have hseq_ok := hsr.1
        unfold SendSequenceOk at hseq_ok
        simp only [show sndState a pre = st from rfl, hka_f, Bool.false_eq_true, ↓reduceIte] at hseq_ok
        obtain ⟨hsyn_nofin, hdata_ok, hfin_ok⟩ := hseq_ok hrst_f
        have hdw := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        unfold DataWindowOk at hdw
        simp only [show sndState a pre = st from rfl, hka_f, Bool.false_eq_true, ↓reduceIte] at hdw
        have hdw' := hdw hrst_f
        have hseg_len_eq : t.seg.segLen =
            t.seg.data.length + (if t.seg.header.flags.syn then 1 else 0) +
              (if t.seg.header.flags.fin then 1 else 0) := by
          unfold Segment.segLen; omega
        have hseg_len_le : t.seg.segLen ≤ 65537 := by
          rw [hseg_len_eq]; cases t.seg.header.flags.syn <;> cases t.seg.header.flags.fin <;> simp <;> omega
        set e_seg : UInt32 := t.seg.header.seq + UInt32.ofNat t.seg.segLen
        set e_data : UInt32 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
        have he_seg_data : e_seg = e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0) := by
          dsimp only [e_seg, e_data]
          unfold Segment.firstDataSeq
          rw [hseg_len_eq]
          have h1nat : (1 : UInt32).toNat = 1 := rfl
          cases t.seg.header.flags.syn <;> cases t.seg.header.flags.fin <;>
            (apply u32_eq_of_toNat_eq; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              u32_add_toNat, u32_ofNat_toNat, h1nat]; omega)
        -- Helper: folding `sentOctets` preserves the per-octet bound whenever `e_data` is in range
        have hfold_ok : ∀ (una' nxt' : UInt32) (inside : Bool) (hs0 : List SentOctet),
            (nxt' - una').toNat ≤ 1073725442 →
            (∀ h ∈ hs0, 1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
              1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat) →
            (0 < t.seg.data.length →
              (∀ i < t.seg.data.length,
                let y := t.seg.firstDataSeq + UInt32.ofNat i
                hs0.any (fun h => h.seq == y) = true ∨
                (1 ≤ (e_data - una').toNat ∧ (e_data - una').toNat ≤ (nxt' - una').toNat))) →
            (0 < t.seg.data.length → le32 e_data nxt' = true) →
            ∀ h ∈ (List.range t.seg.data.length).foldl (fun hs i =>
              let y := t.seg.firstDataSeq + UInt32.ofNat i
              if hs.any (fun h => h.seq == y) then
                hs.map (fun h => if h.seq == y then
                  { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e_data then e_data else h.keepUntil }
                  else h)
              else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                            count := 1, originalInWindow := inside, keepUntil := e_data }]) hs0,
              1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
              1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat := by
          intro una' nxt' inside hs0 hnxt'_b hhs0 hmem_or hed_le
          have hstep : ∀ (xs : List Nat), (∀ i ∈ xs, i < t.seg.data.length) →
              ∀ (hs : List SentOctet), (∀ h ∈ hs, 1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
                1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat) →
              (∀ i < t.seg.data.length,
                let y := t.seg.firstDataSeq + UInt32.ofNat i
                hs.any (fun h => h.seq == y) = true ∨
                (1 ≤ (e_data - una').toNat ∧ (e_data - una').toNat ≤ (nxt' - una').toNat)) →
              ∀ h ∈ xs.foldl (fun hs i =>
                let y := t.seg.firstDataSeq + UInt32.ofNat i
                if hs.any (fun h => h.seq == y) then
                  hs.map (fun h => if h.seq == y then
                    { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e_data then e_data else h.keepUntil }
                    else h)
                else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                              count := 1, originalInWindow := inside, keepUntil := e_data }]) hs,
                1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
                1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat := by
            intro xs
            induction xs with
            | nil => intro _ hs hinv _ h hh; exact hinv h hh
            | cons i rest ihx =>
              intro hxs hs hinv hor
              have hi : i < t.seg.data.length := hxs i List.mem_cons_self
              have hpos : 0 < t.seg.data.length := by omega
              simp only [List.foldl_cons]
              apply ihx (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
              · intro h hh
                by_cases hany : hs.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
                · simp only [hany, ↓reduceIte, List.mem_map] at hh
                  obtain ⟨h0, hh0, rfl⟩ := hh
                  obtain ⟨a1, a2, a3, a4⟩ := hinv h0 hh0
                  by_cases heq : (h0.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
                  · simp only [heq, ↓reduceIte]
                    have hseq_eq : h0.seq = t.seg.firstDataSeq + UInt32.ofNat i := beq_iff_eq.mp heq
                    by_cases hlt : lt32 h0.keepUntil e_data = true
                    · simp only [hlt, ↓reduceIte]
                      have hed_seq : (e_data - h0.seq).toNat = t.seg.data.length - i := by
                        rw [hseq_eq]
                        have hsub : e_data - (t.seg.firstDataSeq + UInt32.ofNat i) =
                            UInt32.ofNat (t.seg.data.length - i) := by
                          dsimp only [e_data]
                          have hadd : t.seg.data.length = i + (t.seg.data.length - i) := by omega
                          have h1 : UInt32.ofNat t.seg.data.length =
                              UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                            apply u32_eq_of_toNat_eq
                            rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                            omega
                          rw [h1, ← u32_add_assoc]
                          exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                        rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                      have hlt_k := (lt32_iff h0.keepUntil e_data).mp hlt
                      have hle_ed := (le32_iff e_data nxt').mp (hed_le hpos)
                      have hsp1 := u32_sub_add_split una' h0.keepUntil e_data
                      have hsp2 := u32_sub_add_split una' e_data nxt'
                      have hsp3 := u32_sub_add_split h0.keepUntil e_data nxt'
                      have hsp4 := u32_sub_add_split una' h0.keepUntil nxt'
                      have hlt_kn : (nxt' - h0.keepUntil).toNat < 4294967296 := (nxt' - h0.keepUntil).toBitVec.isLt
                      have hlt_eu : (e_data - una').toNat < 4294967296 := (e_data - una').toBitVec.isLt
                      have hkn_eq : (nxt' - h0.keepUntil).toNat = (nxt' - una').toNat - (h0.keepUntil - una').toNat := by omega
                      have heu_le : (e_data - h0.keepUntil).toNat ≤ (nxt' - h0.keepUntil).toNat := by omega
                      have heu_eq : (e_data - una').toNat = (e_data - h0.keepUntil).toNat + (h0.keepUntil - una').toNat := by omega
                      exact ⟨by omega, by omega, by omega, by omega⟩
                    · simp only [hlt, ↓reduceIte]
                      exact ⟨a1, a2, a3, a4⟩
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨a1, a2, a3, a4⟩
                · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hh
                  rcases hh with hh0 | rfl
                  · exact hinv h hh0
                  · have hed_b := (hor i hi).resolve_left hany
                    have hed_seq : (e_data - (t.seg.firstDataSeq + UInt32.ofNat i)).toNat = t.seg.data.length - i := by
                      have hsub : e_data - (t.seg.firstDataSeq + UInt32.ofNat i) =
                          UInt32.ofNat (t.seg.data.length - i) := by
                        dsimp only [e_data]
                        have h1 : UInt32.ofNat t.seg.data.length =
                            UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                          apply u32_eq_of_toNat_eq
                          rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                          omega
                        rw [h1, ← u32_add_assoc]
                        exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                      rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                    dsimp only; rw [hed_seq]
                    exact ⟨by omega, by omega, hed_b.1, hed_b.2⟩
              · intro j hj
                rcases hor j hj with hpre_any | hed_b
                · left
                  obtain ⟨h0, hh0, hseq0⟩ := List.any_eq_true.mp hpre_any
                  by_cases hany : hs.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
                  · simp only [hany, ↓reduceIte, List.any_eq_true, List.mem_map]
                    refine ⟨_, ⟨h0, hh0, rfl⟩, ?_⟩
                    split <;> exact hseq0
                  · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_append]
                    exact ⟨h0, Or.inl hh0, hseq0⟩
                · exact Or.inr hed_b
          exact hstep (List.range t.seg.data.length) (fun i hi => List.mem_range.mp hi) hs0 hhs0
            (fun i hi => by
              have hpos : 0 < t.seg.data.length := by omega
              exact hmem_or hpos i hi)
        cases hiss : st.iss with
        | none =>
          obtain ⟨hso0, hsa0, hwnd0, hfin0, hos0, how_st⟩ := hnone hiss
          -- Since `st.iss = none` and `rst = false`, `t.seg.header.flags.syn` MUST be true!
          have hsyn_t : t.seg.header.flags.syn = true := by
            by_cases hsy : t.seg.header.flags.syn = true
            · exact hsy
            · exfalso
              have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
              have hsync := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).1
              have hps_t : (peerSyn pre).isSome = true := by
                unfold synced phase established at hsync
                rw [show sndState a pre = st from rfl, hsa0, hfin0, hos0] at hsync
                cases hps1 : (peerSyn pre).isSome <;> simp [hps1] at hsync ⊢
              have hpa_pre : pendingAbort a pre = false := by
                by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
              rcases how_st hev_ok.2.1 hpa_pre with ⟨hps_f, _⟩ | ⟨_, o, how0⟩ | ⟨rsts, tail, hall_rst, how0⟩
              · rw [hps_t] at hps_f; cases hps_f
              · have hor := hsr.2.2.1; rw [how0] at hor
                rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
                · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; rw [hrst_f] at hrep; cases hrep.2.2.2.1
                · rw [hrst_f] at h1; cases h1
                · rw [hrst_f] at h1; cases h1
              · have hor := hsr.2.2.1; rw [how0] at hor
                cases rsts with
                | nil =>
                  simp only [List.nil_append] at hor
                  rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
                  · unfold TcpProtoSpec.ReplyOk at hrep; rw [hsy_f] at hrep; cases hrep.1
                  · rw [hrst_f] at h1; cases h1
                  · rw [hrst_f] at h1; cases h1
                | cons hd tl =>
                  obtain ⟨orig, rfl⟩ := hall_rst hd List.mem_cons_self
                  simp only [List.cons_append] at hor
                  rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
                  · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; rw [hrst_f] at hrep; cases hrep.2.2.2.1
                  · rw [hrst_f] at h1; cases h1
                  · rw [hrst_f] at h1; cases h1
          have hnofin : t.seg.header.flags.fin = false := hsyn_nofin hsyn_t
          have hfin'_none : ourFinSeq (pre ++ [.sent t]) = none := by
            rw [hfin'_eq, hfin0]; simp [hnofin]
          have hst'_val : st' = { st with iss := some t.seg.header.seq, nxt := e_seg, una := t.seg.header.seq } := by
            rw [hst'_eq]; simp [sndStep, hskip_f, hiss, Segment.isSyn, hsyn_t, e_seg]
          have hnxt_sub : (e_seg - t.seg.header.seq).toNat = t.seg.segLen := by
            dsimp only [e_seg]
            rw [u32_add_sub_cancel_left, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
          have he_data_eq : e_data = e_seg := by
            rw [he_seg_data, hnofin]; simp only [Bool.false_eq_true, ↓reduceIte, show UInt32.ofNat 0 = 0 from rfl]
            exact (u32_add_zero e_data).symm
          unfold SndOctetsInv; dsimp only
          rw [show sndState a (pre ++ [.sent t]) = st' from rfl, hst'_val, hps_id, hfin'_none]
          refine ⟨(fun h => by cases h),
            (fun iss' h => ⟨(fun _ => ⟨(by obtain rfl := Option.some.inj h; rfl), (by rw [hnxt_sub, hseg_len_eq, hsyn_t]; simp; omega)⟩),
              (fun _ => by obtain rfl := Option.some.inj h; rfl)⟩),
            (fun h => by rw [hsa0] at h; cases h),
            (fun _ h => by cases h),
            (fun _ _ _ h => by rw [hwnd0] at h; cases h),
            (fun _ => ⟨(by rw [hnxt_sub]; omega), ?_⟩)⟩
          dsimp only at hso_eq
          rw [hso_eq, show sndState a pre = st from rfl, hskip_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply hfold_ok t.seg.header.seq e_seg _ (sentOctets a pre) (by rw [hnxt_sub]; omega)
            (fun h hh => by rw [hso0] at hh; cases hh)
          · intro hpos _ _
            right
            rw [he_data_eq, hnxt_sub]
            exact ⟨by rw [hseg_len_eq]; omega, le_rfl⟩
          · intro _
            rw [he_data_eq]
            exact (le32_iff _ _).mpr (by simp)
        | some iss =>
          have hiss_some : st.iss.isSome = true := by rw [hiss]; rfl
          obtain ⟨hnxt_le, hheld⟩ := hsome hiss_some
          have hst'_val : st' = { st with nxt := if lt32 st.nxt e_seg then e_seg else st.nxt } := by
            rw [hst'_eq]; simp [sndStep, hskip_f, hiss, e_seg]
          have hst'_iss : st'.iss = some iss := by rw [hst'_val, hiss]
          have hst'_una : st'.una = st.una := by rw [hst'_val]
          have hst'_wnd : st'.wnd = st.wnd := by rw [hst'_val]
          have hst'_sa : st'.synAcked = st.synAcked := by rw [hst'_val]
          have hst'_nxt : st'.nxt = if lt32 st.nxt e_seg then e_seg else st.nxt := by rw [hst'_val]
          -- Helper: bound on `(st'.nxt - st.una).toNat` and `ourFinSeq` preservation
          have hmain_nxt :
              (∀ f, ourFinSeq (pre ++ [.sent t]) = some f → st'.nxt = f + 1) ∧
              (st'.nxt - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) ∧
              (st.nxt - st.una).toNat ≤ (st'.nxt - st.una).toNat ∧
              (0 < t.seg.data.length →
                le32 e_data st'.nxt = true ∧
                (∀ i < t.seg.data.length,
                  let y := t.seg.firstDataSeq + UInt32.ofNat i
                  (sentOctets a pre).any (fun h => h.seq == y) = true ∨
                  (1 ≤ (e_data - st.una).toNat ∧ (e_data - st.una).toNat ≤ (st'.nxt - st.una).toNat))) := by
            -- First bound `(e_data - st.una)` when `0 < t.seg.data.length`
            have he_data_bound : 0 < t.seg.data.length →
                (e_data - st.una).toNat ≤ max (st.nxt - st.una).toNat 1073725441 ∨
                (∃ h ∈ sentOctets a pre, h.seq = t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) := by
              intro hpos
              have hlast_ok := hdw' (t.seg.data.length - 1) (by omega)
              set y_last := t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)
              have hed_last : e_data = y_last + 1 := by
                dsimp only [e_data, y_last]
                have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                  apply u32_eq_of_toNat_eq
                  rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                rw [h1, u32_add_assoc]
              cases hpw : peerAckWindow a pre with
              | none =>
                rw [hpw] at hlast_ok
                have hsyn_t : t.seg.header.flags.syn = true := hlast_ok
                have hwnd_none : st.wnd = none := by
                  unfold peerAckWindow at hpw
                  rw [show sndState a pre = st from rfl] at hpw
                  cases hw0 : st.wnd with
                  | none => rfl
                  | some _ => rw [hw0] at hpw; cases hpw
                have huna_iss : st.una = iss := (hiss_eq iss hiss).2 hwnd_none
                have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsyn_t iss hiss
                have hed_val : (e_data - st.una).toNat = 1 + t.seg.data.length := by
                  dsimp only [e_data]; unfold Segment.firstDataSeq
                  simp only [hsyn_t, ↓reduceIte, hseq_iss, huna_iss]
                  have h1 : iss + 1 + UInt32.ofNat t.seg.data.length - iss =
                      UInt32.ofNat (1 + t.seg.data.length) := by
                    have h2 : UInt32.ofNat (1 + t.seg.data.length) = 1 + UInt32.ofNat t.seg.data.length := by
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (1 + _) % _; omega
                    rw [h2, u32_add_assoc]; exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                  rw [h1, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                left; omega
              | some pw =>
                rw [hpw] at hlast_ok
                unfold peerAckWindow at hpw
                rw [show sndState a pre = st from rfl] at hpw
                cases hw0 : st.wnd with
                | none => rw [hw0] at hpw; cases hpw
                | some w3 =>
                  rw [hw0] at hpw
                  simp only [Option.map_some, Option.some.injEq] at hpw
                  subst hpw
                  have hw_le := hwnd_le w3.1 w3.2.1 w3.2.2 hw0
                  rcases hlast_ok with h1 | ⟨h1, h2⟩ | ⟨hsb, _, _⟩
                  · left
                    have : (e_data - st.una).toNat = (y_last - st.una).toNat + 1 := by
                      rw [hed_last]
                      have hsp : (y_last + 1 - st.una).toNat = ((y_last - st.una).toNat + 1) % 4294967296 := by
                        rw [u32_add_sub_assoc, u32_add_toNat]; rfl
                      rw [hsp, Nat.mod_eq_of_lt (by omega)]
                    omega
                  · left
                    have : (e_data - st.una).toNat = 1 := by
                      rw [hed_last, u32_add_sub_assoc, u32_add_toNat, h2]; rfl
                    omega
                  · right
                    unfold sentBefore at hsb
                    obtain ⟨h, hh, heq⟩ := List.any_eq_true.mp hsb
                    exact ⟨h, hh, beq_iff_eq.mp heq⟩
            -- Notice `y_last = h.seq` also implies `(e_data - st.una)` is either `≤ st.nxt - st.una` or wrapped near `2^32`!
            have he_seg_ok : (st'.nxt - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) ∧
                (st.nxt - st.una).toNat ≤ (st'.nxt - st.una).toNat ∧
                (∀ f, ourFinSeq (pre ++ [.sent t]) = some f → st'.nxt = f + 1) := by
              -- Split on whether `ourFinSeq pre` was already `some f`
              cases hof : ourFinSeq pre with
              | some f =>
                have hfin'_same : ourFinSeq (pre ++ [.sent t]) = some f := by rw [hfin'_eq, hof]
                have hnxt_f : st.nxt = f + 1 := (hfin_nxt f hof).2.1
                have hps_f : (peerSyn pre).isSome = true := (hfin_nxt f hof).2.2
                -- `st.nxt` CANNOT advance when `ourFinSeq pre = some f`!
                have hnot_lt : lt32 st.nxt e_seg = false := by
                  by_cases hft : t.seg.header.flags.fin = true
                  · have hfeq : finSeqOf t.seg = f := by
                      have := hfin_ok hft; rw [hof] at this; exact this
                    have he_eq : e_seg = f + 1 := by
                      dsimp only [e_seg]; rw [← hfeq]; unfold finSeqOf
                      have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                      show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                      omega
                    rw [hnxt_f, he_eq]; exact lt32_self _
                  · have hft_f : t.seg.header.flags.fin = false := Bool.eq_false_iff.mpr hft
                    by_cases hpos : 0 < t.seg.data.length
                    · have hlast := (hdata_ok (t.seg.data.length - 1) (by omega)).2 f hof
                      have he_eq : e_seg = (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) + 1 := by
                        rw [he_seg_data, hft_f]
                        simp only [Bool.false_eq_true, ↓reduceIte, e_data, show UInt32.ofNat 0 = 0 from rfl, u32_add_zero]
                        have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                          apply u32_eq_of_toNat_eq
                          rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                        rw [h1, u32_add_assoc]
                      rw [hnxt_f, he_eq]
                      have hlt_f := (lt32_iff _ _).mp hlast
                      have hdiff : (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1) + 1 - (f + 1)).toNat =
                          (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1) - f).toNat := by
                        rw [u32_add_sub_add_right]
                      rw [Bool.eq_false_iff]; intro hc
                      have hlt_c := (lt32_iff _ _).mp hc
                      rw [hdiff] at hlt_c
                      have hsum := u32_sub_add_split f (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) f
                      have h0 : (f - f).toNat = 0 := by simp
                      rw [h0] at hsum; omega
                    · have hd0 : t.seg.data.length = 0 := by omega
                      by_cases hsy : t.seg.header.flags.syn = true
                      · by_cases hack : t.seg.header.flags.ack = true
                        · have hnsa : st.synAcked = false := (hsr.2.2.2.2.2.1 hsy hack).2.1
                          have huna_iss : st.una = iss := ((hiss_eq iss hiss).1 hnsa).1
                          have hnxt_pos : 1 ≤ (st.nxt - iss).toNat := by
                            rw [← huna_iss]; exact ((hiss_eq iss hiss).1 hnsa).2
                          have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsy iss hiss
                          have he_eq : e_seg = iss + 1 := by
                            dsimp only [e_seg]; rw [hseq_iss, hseg_len_eq, hd0, hsy, hft_f]; simp
                          rw [he_eq, Bool.eq_false_iff]; intro hc
                          have hlt_c := (lt32_iff _ _).mp hc
                          have hsp := u32_sub_add_split iss st.nxt (iss + 1)
                          have h1 : (iss + 1 - iss).toNat = 1 := by
                            rw [u32_add_sub_cancel_left]; rfl
                          have hnxt_b : (st.nxt - iss).toNat ≤ 1073725442 := by
                            rw [← huna_iss]; cases hof0 : (ourFinSeq pre).isSome <;> simp [hof0] at hnxt_le <;> omega
                          rw [h1] at hsp; omega
                        · exfalso
                          have hph := hsr.2.2.2.2.1 hsy (Bool.eq_false_iff.mpr hack)
                          unfold phase at hph
                          rcases hph with hph | hph <;>
                            (cases h1 : established a pre <;> cases hof1 : (ourFinSeq pre).isSome <;> simp [h1, hps_f, hof1] at hph)
                      · have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
                        have hle_seq := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                        have he_eq : e_seg = t.seg.header.seq := by
                          dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft_f]; simp
                        rw [he_eq, Bool.eq_false_iff]; intro hc
                        have h1 := (lt32_iff st.nxt t.seg.header.seq).mp hc
                        have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                        have hsp := u32_sub_add_split st.nxt t.seg.header.seq st.nxt
                        have h0 : (st.nxt - st.nxt).toNat = 0 := by simp
                        rw [h0] at hsp; omega
                have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, hnot_lt]; rfl
                rw [hnxt_eq, hfin'_same]
                exact ⟨by simpa [hof] using hnxt_le, le_rfl, fun f' hf' => by obtain rfl := Option.some.inj hf'; exact hnxt_f⟩
              | none =>
                have hnxt_le0 : (st.nxt - st.una).toNat ≤ 1073725441 := by simpa [hof] using hnxt_le
                by_cases hlt : lt32 st.nxt e_seg = true
                · have hnxt_eq : st'.nxt = e_seg := by rw [hst'_nxt, hlt]; rfl
                  have hlt_v := (lt32_iff st.nxt e_seg).mp hlt
                  -- Bound `(e_seg - st.una).toNat`
                  have he_seg_b : (e_seg - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) := by
                    by_cases hpos : 0 < t.seg.data.length
                    · rcases he_data_bound hpos with hle_ed | ⟨h0, hh0, hseq0⟩
                      · have hfin_add : (e_seg - st.una).toNat ≤ (e_data - st.una).toNat + (if t.seg.header.flags.fin then 1 else 0) := by
                          rw [he_seg_data]
                          have hsp : (e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0) - st.una).toNat =
                              ((e_data - st.una).toNat + (if t.seg.header.flags.fin then 1 else 0)) % 4294967296 := by
                            rw [u32_add_sub_assoc, u32_add_toNat, u32_ofNat_toNat]
                            cases t.seg.header.flags.fin <;> simp
                          rw [hsp, Nat.mod_eq_of_lt (by cases t.seg.header.flags.fin <;> simp <;> omega)]
                        cases hft : t.seg.header.flags.fin
                        · simp only [hft, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfin_add
                          omega
                        · have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                            rw [hfin'_eq, hof]; simp [hft, hrst_f]
                          simp only [hof', ↓reduceIte]
                          simp only [hft, ↓reduceIte] at hfin_add
                          omega
                      · -- `y_last = h0.seq` for `h0 ∈ sentOctets a pre`
                        obtain ⟨b1, b2, b3, b4⟩ := hheld h0 hh0
                        have hed_last : e_data = h0.seq + 1 := by
                          rw [hseq0]; dsimp only [e_data]
                          have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                            apply u32_eq_of_toNat_eq
                            rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                          rw [h1, u32_add_assoc]
                        -- `(h0.keepUntil - h0.seq) ≥ 1`, so `e_data = h0.seq + 1` satisfies `le32 e_data h0.keepUntil`!
                        have hle_ed_nxt : le32 e_data st.nxt = true := by
                          rw [le32_iff, hed_last]
                          have hsp1 := u32_sub_add_split (h0.seq + 1) h0.keepUntil st.nxt
                          have hsp2 := u32_sub_add_split st.una h0.keepUntil st.nxt
                          have hsp3 := u32_sub_add_split h0.seq (h0.seq + 1) h0.keepUntil
                          have h1 : (h0.seq + 1 - h0.seq).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
                          have hlt1 : (st.nxt - h0.keepUntil).toNat < 4294967296 := (st.nxt - h0.keepUntil).toBitVec.isLt
                          have hlt2 : (h0.keepUntil - (h0.seq + 1)).toNat < 4294967296 := (h0.keepUntil - (h0.seq + 1)).toBitVec.isLt
                          rw [h1] at hsp3
                          have hku_nxt : (st.nxt - h0.keepUntil).toNat = (st.nxt - st.una).toNat - (h0.keepUntil - st.una).toNat := by omega
                          have h1_ku : (h0.keepUntil - (h0.seq + 1)).toNat = (h0.keepUntil - h0.seq).toNat - 1 := by omega
                          omega
                        cases hft : t.seg.header.flags.fin with
                        | false =>
                          exfalso
                          have he_eq : e_seg = e_data := by
                            rw [he_seg_data, hft]; simp only [Bool.false_eq_true, ↓reduceIte, show UInt32.ofNat 0 = 0 from rfl]; exact u32_add_zero _
                          rw [he_eq] at hlt_v
                          have h2 := (le32_iff e_data st.nxt).mp hle_ed_nxt
                          have hsp := u32_sub_add_split st.nxt e_data st.nxt
                          have h0' : (st.nxt - st.nxt).toNat = 0 := by simp
                          rw [h0'] at hsp; omega
                        | true =>
                          have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                            rw [hfin'_eq, hof]; simp [hft, hrst_f]
                          simp only [hof', ↓reduceIte]
                          have he_eq : e_seg = e_data + 1 := by rw [he_seg_data, hft]; simp
                          have h2 := (le32_iff e_data st.nxt).mp hle_ed_nxt
                          have hsp := u32_sub_add_split st.nxt e_data (e_data + 1)
                          have h1 : (e_data + 1 - e_data).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
                          rw [he_eq] at hlt_v ⊢
                          have hsp2 := u32_sub_add_split st.una st.nxt (e_data + 1)
                          have hstep1 : (e_data + 1 - st.nxt).toNat = 1 := by
                            have hsp3 := u32_sub_add_split e_data st.nxt (e_data + 1)
                            rw [h1] at hsp3; omega
                          omega
                    · -- `t.seg.data.length = 0`
                      have hd0 : t.seg.data.length = 0 := by omega
                      by_cases hsy : t.seg.header.flags.syn = true
                      · have hnf : t.seg.header.flags.fin = false := hsyn_nofin hsy
                        have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsy iss hiss
                        have hnsa : st.synAcked = false := by
                          by_cases hack : t.seg.header.flags.ack = true
                          · exact (hsr.2.2.2.2.2.1 hsy hack).2.1
                          · have hph := hsr.2.2.2.2.1 hsy (Bool.eq_false_iff.mpr hack)
                            by_contra hsa
                            have hps := hsyn_ps (Bool.eq_true_of_not_eq_false hsa)
                            unfold phase at hph
                            rcases hph with hph | hph <;>
                              (cases h1 : established a pre <;> cases hof1 : (ourFinSeq pre).isSome <;> simp [h1, hps, hof1] at hph)
                        have huna_iss : st.una = iss := ((hiss_eq iss hiss).1 hnsa).1
                        have he_val : (e_seg - st.una).toNat = 1 := by
                          dsimp only [e_seg]; rw [hseq_iss, huna_iss, hseg_len_eq, hd0, hsy, hnf]
                          simp [u32_add_sub_cancel_left]
                        omega
                      · have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
                        have hle_seq := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                        cases hft : t.seg.header.flags.fin with
                        | false =>
                          exfalso
                          have he_eq : e_seg = t.seg.header.seq := by
                            dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft]; simp
                          rw [he_eq] at hlt_v
                          have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                          have hsp := u32_sub_add_split st.nxt t.seg.header.seq st.nxt
                          have h0' : (st.nxt - st.nxt).toNat = 0 := by simp
                          rw [h0'] at hsp; omega
                        | true =>
                          have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                            rw [hfin'_eq, hof]; simp [hft, hrst_f]
                          simp only [hof', ↓reduceIte]
                          have he_eq : e_seg = t.seg.header.seq + 1 := by
                            dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft]; simp
                          have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                          rw [he_eq] at hlt_v ⊢
                          have hsp2 := u32_sub_add_split st.una st.nxt (t.seg.header.seq + 1)
                          have hsp3 := u32_sub_add_split t.seg.header.seq st.nxt (t.seg.header.seq + 1)
                          have h1 : (t.seg.header.seq + 1 - t.seg.header.seq).toNat = 1 := by
                            rw [u32_add_sub_cancel_left]; rfl
                          rw [h1] at hsp3
                          omega
                  have hgrow : (st.nxt - st.una).toNat ≤ (e_seg - st.una).toNat := by
                    have hsp := u32_sub_add_split st.una st.nxt e_seg
                    omega
                  refine ⟨by rw [hnxt_eq]; exact he_seg_b, by rw [hnxt_eq]; exact hgrow, ?_⟩
                  intro f hf
                  rw [hfin'_eq, hof] at hf
                  cases hft : t.seg.header.flags.fin with
                  | false => simp [hft] at hf
                  | true =>
                    simp only [hft, hrst_f, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at hf
                    rw [hnxt_eq, ← hf]
                    dsimp only [e_seg]; unfold finSeqOf
                    have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                    apply u32_eq_of_toNat_eq
                    rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                    show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                    omega
                · have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, Bool.eq_false_iff.mpr hlt]; rfl
                  refine ⟨by rw [hnxt_eq]; omega, by rw [hnxt_eq], ?_⟩
                  intro f hf
                  rw [hfin'_eq, hof] at hf
                  cases hft : t.seg.header.flags.fin with
                  | false => simp [hft] at hf
                  | true =>
                    exfalso
                    have hle_f := hfin_ok hft
                    rw [hof] at hle_f
                    have he_eq : e_seg = finSeqOf t.seg + 1 := by
                      dsimp only [e_seg]; unfold finSeqOf
                      have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                      show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                      omega
                    have h1 := (le32_iff st.nxt (finSeqOf t.seg)).mp hle_f
                    have hlt_e : lt32 st.nxt e_seg = true := by
                      rw [lt32_iff, he_eq, u32_add_sub_assoc, u32_add_toNat]
                      have hlt_b : (finSeqOf t.seg - st.nxt).toNat < 2147483647 := by
                        have hsy_f : t.seg.header.flags.syn = false := by
                          cases h : t.seg.header.flags.syn
                          · rfl
                          · have := hsyn_nofin h; rw [hft] at this; cases this
                        have hle_s := (le32_iff t.seg.header.seq st.nxt).mp (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                        have hfseq : finSeqOf t.seg = t.seg.header.seq + UInt32.ofNat t.seg.data.length := by
                          unfold finSeqOf; rw [hseg_len_eq, hsy_f, hft]; simp
                        rw [hfseq]
                        have hsp := u32_sub_add_split t.seg.header.seq st.nxt (t.seg.header.seq + UInt32.ofNat t.seg.data.length)
                        rw [u32_add_sub_cancel_left, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at hsp
                        have hlt_sub : (t.seg.header.seq + UInt32.ofNat t.seg.data.length - st.nxt).toNat < 4294967296 :=
                          (t.seg.header.seq + UInt32.ofNat t.seg.data.length - st.nxt).toBitVec.isLt
                        rw [hfseq] at h1
                        omega
                      have h1nat : (1 : UInt32).toNat = 1 := rfl
                      rw [h1nat, Nat.mod_eq_of_lt (by omega)]; omega
                    exact hlt hlt_e
            refine ⟨he_seg_ok.2.2, he_seg_ok.1, he_seg_ok.2.1, fun hpos => ?_⟩
            have hle_ed_eseg : le32 e_data e_seg = true := by
              rw [le32_iff, he_seg_data, u32_add_sub_cancel_left, u32_ofNat_toNat]
              cases t.seg.header.flags.fin <;> decide
            have hle_ed_nxt' : le32 e_data st'.nxt = true := by
              by_cases hlt : lt32 st.nxt e_seg = true
              · have : st'.nxt = e_seg := by rw [hst'_nxt, hlt]; rfl
                rw [this]; exact hle_ed_eseg
              · have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, Bool.eq_false_iff.mpr hlt]; rfl
                rw [hnxt_eq]
                rcases he_data_bound hpos with hle_ed | ⟨h0, hh0, hseq0⟩
                · have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
                    cases h0 : (ourFinSeq pre).isSome <;> simp [h0] at hnxt_le <;> omega
                  have hed_b : (e_data - st.una).toNat ≤ 1073725442 := by omega
                  rw [le32_iff]
                  have hsp1 := u32_sub_add_split st.una e_data st.nxt
                  have hsp2 := u32_sub_add_split st.una st.nxt e_data
                  have hlt_a : (st.nxt - e_data).toNat < 4294967296 := (st.nxt - e_data).toBitVec.isLt
                  have hlt_b : (e_data - st.nxt).toNat < 4294967296 := (e_data - st.nxt).toBitVec.isLt
                  by_cases hle_u : (e_data - st.una).toNat ≤ (st.nxt - st.una).toNat
                  · omega
                  · exfalso
                    have hlt_ed : lt32 st.nxt e_data = true := (lt32_iff _ _).mpr ⟨by omega, by omega⟩
                    have hlt_eseg : lt32 st.nxt e_seg = true := by
                      rw [lt32_iff, he_seg_data]
                      have hsp3 := u32_sub_add_split st.nxt e_data (e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0))
                      rw [u32_add_sub_cancel_left, u32_ofNat_toNat] at hsp3
                      have h1 := (lt32_iff _ _).mp hlt_ed
                      cases hft : t.seg.header.flags.fin <;> simp [hft] at hsp3 ⊢ <;> omega
                    exact hlt hlt_eseg
                · obtain ⟨b1, b2, b3, b4⟩ := hheld h0 hh0
                  have hed_last : e_data = h0.seq + 1 := by
                    rw [hseq0]; dsimp only [e_data]
                    have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                    rw [h1, u32_add_assoc]
                  rw [le32_iff, hed_last]
                  have hsp1 := u32_sub_add_split (h0.seq + 1) h0.keepUntil st.nxt
                  have hsp2 := u32_sub_add_split st.una h0.keepUntil st.nxt
                  have hsp3 := u32_sub_add_split h0.seq (h0.seq + 1) h0.keepUntil
                  have h1 : (h0.seq + 1 - h0.seq).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
                  have hlt1 : (st.nxt - h0.keepUntil).toNat < 4294967296 := (st.nxt - h0.keepUntil).toBitVec.isLt
                  have hlt2 : (h0.keepUntil - (h0.seq + 1)).toNat < 4294967296 := (h0.keepUntil - (h0.seq + 1)).toBitVec.isLt
                  have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
                    cases h0' : (ourFinSeq pre).isSome <;> simp [h0'] at hnxt_le <;> omega
                  rw [h1] at hsp3
                  have hku_nxt : (st.nxt - h0.keepUntil).toNat = (st.nxt - st.una).toNat - (h0.keepUntil - st.una).toNat := by omega
                  have h1_ku : (h0.keepUntil - (h0.seq + 1)).toNat = (h0.keepUntil - h0.seq).toNat - 1 := by omega
                  omega
            refine ⟨hle_ed_nxt', fun i hi => ?_⟩
            by_cases hany : (sentOctets a pre).any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
            · exact Or.inl hany
            · right
              have hdw_i := hdw' i hi
              set yi := t.seg.firstDataSeq + UInt32.ofNat i
              have hed_yi : (e_data - yi).toNat = t.seg.data.length - i := by
                dsimp only [e_data, yi]
                have hsub : t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length - (t.seg.firstDataSeq + UInt32.ofNat i) =
                    UInt32.ofNat (t.seg.data.length - i) := by
                  have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                    apply u32_eq_of_toNat_eq
                    rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; omega
                  rw [h1, ← u32_add_assoc]
                  exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
              have hed_range : 1 ≤ (e_data - st.una).toNat ∧ (e_data - st.una).toNat ≤ 1073790977 := by
                cases hpw : peerAckWindow a pre with
                | none =>
                  rw [hpw] at hdw_i
                  have hsyn_t : t.seg.header.flags.syn = true := hdw_i
                  have hwnd_none : st.wnd = none := by
                    unfold peerAckWindow at hpw; rw [show sndState a pre = st from rfl] at hpw
                    cases hw0 : st.wnd with
                    | none => rfl
                    | some _ => rw [hw0] at hpw; cases hpw
                  have huna_iss : st.una = iss := (hiss_eq iss hiss).2 hwnd_none
                  have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsyn_t iss hiss
                  have hed_val : (e_data - st.una).toNat = 1 + t.seg.data.length := by
                    dsimp only [e_data]; unfold Segment.firstDataSeq
                    simp only [hsyn_t, ↓reduceIte, hseq_iss, huna_iss]
                    have h1 : iss + 1 + UInt32.ofNat t.seg.data.length - iss = UInt32.ofNat (1 + t.seg.data.length) := by
                      have h2 : UInt32.ofNat (1 + t.seg.data.length) = 1 + UInt32.ofNat t.seg.data.length := by
                        apply u32_eq_of_toNat_eq
                        rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (1 + _) % _; omega
                      rw [h2, u32_add_assoc]; exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                    rw [h1, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                  omega
                | some pw =>
                  rw [hpw] at hdw_i
                  unfold peerAckWindow at hpw; rw [show sndState a pre = st from rfl] at hpw
                  cases hw0 : st.wnd with
                  | none => rw [hw0] at hpw; cases hpw
                  | some w3 =>
                    rw [hw0] at hpw; simp only [Option.map_some, Option.some.injEq] at hpw; subst hpw
                    have hw_le := hwnd_le w3.1 w3.2.1 w3.2.2 hw0
                    have hsp := u32_sub_add_split st.una yi e_data
                    rcases hdw_i with h1 | ⟨_, h2⟩ | ⟨hsb, _, _⟩
                    · omega
                    · rw [h2] at hsp; omega
                    · exact absurd hsb hany
              have hle_ed := (le32_iff _ _).mp hle_ed_nxt'
              have hnxt'_b : (st'.nxt - st.una).toNat ≤ 1073725442 := by
                have := he_seg_ok.1
                cases hof' : (ourFinSeq (pre ++ [.sent t])).isSome <;> simp [hof'] at this <;> omega
              have hsp := u32_sub_add_split st.una e_data st'.nxt
              exact ⟨hed_range.1, by omega⟩
          unfold SndOctetsInv; dsimp only
          rw [show sndState a (pre ++ [.sent t]) = st' from rfl, hps_id, hst'_iss, hst'_una, hst'_wnd, hst'_sa]
          refine ⟨(fun h => by cases h),
            (fun iss' h => by
              obtain rfl := Option.some.inj h
              exact ⟨fun hnsa => ⟨((hiss_eq iss hiss).1 hnsa).1,
                Nat.le_trans ((hiss_eq iss hiss).1 hnsa).2 hmain_nxt.2.2.1⟩,
                (hiss_eq iss hiss).2⟩),
            hsyn_ps,
            (fun f hf => ⟨rfl, hmain_nxt.1 f hf, ?_⟩),
            hwnd_le,
            (fun _ => ⟨hmain_nxt.2.1, ?_⟩)⟩
          · rw [hfin'_eq] at hf
            cases hof0 : ourFinSeq pre with
            | some f0 => exact (hfin_nxt f0 hof0).2.2
            | none =>
              rw [hof0] at hf
              cases hft : t.seg.header.flags.fin with
              | false => simp [hft] at hf
              | true =>
                have hsy_f : t.seg.header.flags.syn = false := by
                  cases hsy : t.seg.header.flags.syn
                  · rfl
                  · have := hsyn_nofin hsy; rw [hft] at this; cases this
                have hsync := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).1
                unfold synced phase established at hsync
                cases hps0 : (peerSyn pre).isSome with
                | true => rfl
                | false =>
                  rw [hps0] at hsync
                  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsync
                  cases h0 : (ourSyns pre).isEmpty <;> simp [h0] at hsync
          dsimp only at hso_eq
          rw [hso_eq, show sndState a pre = st from rfl, hskip_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply hfold_ok st.una st'.nxt _ (sentOctets a pre) (by have := hmain_nxt.2.1; split at this <;> omega)
            (fun h hh => by obtain ⟨a1, a2, a3, a4⟩ := hheld h hh; exact ⟨a1, a2, a3, le_trans a4 hmain_nxt.2.2.1⟩)
            (fun hpos => (hmain_nxt.2.2.2 hpos).2)
            (fun hpos => (hmain_nxt.2.2.2 hpos).1)

/-- The outstanding sequence space fits the largest scaled peer window,
with one sequence position for an initial SYN or a probe and one for FIN. -/
theorem sndFlight_le_window_max_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat ≤
      1073725441 + (if (ourFinSeq p).isSome then 1 else 0) :=
  ((sndOctetsInv_of_eventOk events).2.2.2.2.2 selected).1

theorem sndFlight_lt_half_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat < 2147483648 := by
  have bound := sndFlight_le_window_max_of_eventOk events selected
  split_ifs at bound <;> omega

/-- A FIN can be recorded only after the peer's SYN. -/
theorem ourFinSeq_none_of_peerSyn_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (noPeer : (peerSyn p).isSome = false) : ourFinSeq p = none := by
  cases fin : ourFinSeq p with
  | none => rfl
  | some n =>
    have peer := ((sndOctetsInv_of_eventOk events).2.2.2.1 n fin).2.2
    rw [noPeer] at peer
    cases peer

/-- Before ISS is chosen, no send window is set. -/
theorem wnd_none_of_iss_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (h : (sndState a p).iss = none) : (sndState a p).wnd = none :=
  ((sndOctetsInv_of_eventOk events).1 h).2.2.1

/-- Before ISS is chosen, the retransmission queue is empty. -/
theorem sentOctets_nil_of_iss_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (h : (sndState a p).iss = none) : sentOctets a p = [] :=
  ((sndOctetsInv_of_eventOk events).1 h).1

/-- Every retained octet's `keepUntil` lies 1 to 65535 past its own sequence
number, and 1 to SND.NXT - SND.UNA past SND.UNA. -/
theorem sentOctets_held_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ∀ h ∈ sentOctets a p,
      1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
      1 ≤ (h.keepUntil - (sndState a p).una).toNat ∧
      (h.keepUntil - (sndState a p).una).toNat ≤ ((sndState a p).nxt - (sndState a p).una).toNat :=
  ((sndOctetsInv_of_eventOk events).2.2.2.2.2 selected).2

end Outstanding

#print axioms sndFlight_le_window_max_of_eventOk
#print axioms sndFlight_lt_half_of_eventOk
#print axioms sentOctets_held_of_eventOk

/-! ## The send window is taken before the peer's FIN

RFC 9293 section 3.10.7.4, fifth check: "If SND.UNA =< SEG.ACK =< SND.NXT,
the send window should be updated". With the RFC 5961 section 5.2 ACK check
and MAX.SND.WND uncapped, no ACK is processed before SND.WND is first set
except one that sets it: until then MAX.SND.WND is 0, so a processed ACK lies
in [SND.UNA, SND.NXT], and the update test passes with no window to compare.

* `sndStep_wnd_isSome`: once SND.WND is set, no event clears it.
* `sndStep_wnd_isSome_of_range`: a processed ACK in [SND.UNA, SND.NXT] sets
  SND.WND when none is set.
* `synced_process_ack_range`: a segment the synchronized checks process
  carries an ACK, in [SND.UNA, SND.NXT] while MAX.SND.WND is 0.
* `process_ack_of_wnd_none`: with no window set, a processed segment carries
  an ACK once the peer's SYN is processed, and its ACK lies in
  [SND.UNA, SND.NXT].
* `wnd_none_maxWnd_zero`: with no window set, MAX.SND.WND is 0 and our SYN is
  not acknowledged.
* `iss_isSome_of_ourFinSeq`: a log with our FIN has its ISS chosen.
-/

section WndSet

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

/-- A processed ACK in [SND.UNA, SND.NXT] sets SND.WND when none is set: with
no window to compare the update test passes. -/
theorem sndStep_wnd_isSome_of_range (a : Agreed) (st : SndState) (pre : List Event) (r : Rx)
    (hw : st.wnd = none) (hp : r.d.action = .process) (hack : r.seg.header.flags.ack = true)
    (hiss : st.iss.isSome = true)
    (h1 : le32 st.una r.seg.header.ack = true) (h2 : le32 r.seg.header.ack st.nxt = true) :
    (sndStep a st (pre, .received r)).wnd.isSome = true := by
  unfold sndStep
  simp [hp, hack, hiss, hw, h1, h2]

/-- A segment the synchronized checks process (`SyncedActionOk`) carries an
ACK ("if the ACK bit is off, drop the segment and return", RFC 9293 §3.10.7.4);
with the RFC 5961 §5.2 ACK check, MAX.SND.WND uncapped and 0, its ACK
lies in [SND.UNA, SND.NXT] ("All incoming segments whose ACK value doesn't
satisfy the above condition MUST be discarded and an ACK sent back"). -/
theorem synced_process_ack_range {cfg : LocalConfig} {a : Agreed} {p : List Event} {r : Rx}
    (hmit : cfg.rfc5961Ack = true) (hcap : cfg.maxSndWndCap = none)
    (hmw : (sndState a p).maxWnd = 0) (h : SyncedActionOk cfg a p r .process) :
    r.seg.header.flags.ack = true ∧
      le32 (sndState a p).una r.seg.header.ack = true ∧
      le32 r.seg.header.ack (sndState a p).nxt = true := by
  unfold SyncedActionOk at h
  dsimp only at h
  split at h
  · exfalso
    split at h
    · split at h
      · unfold ChallengeOk at h; rcases h with h | ⟨-, -, h⟩ <;> cases h
      · cases h
    · split at h <;> cases h
  · split at h
    · exfalso; unfold ChallengeOk at h; rcases h with h | ⟨-, -, h⟩ <;> cases h
    · split at h
      · exfalso; split at h <;> cases h
      · split at h
        · exfalso; cases h
        · rename_i hnack
          have hack : r.seg.header.flags.ack = true := by
            cases hb : r.seg.header.flags.ack
            · exact absurd hb hnack
            · rfl
          refine ⟨hack, ?_⟩
          have hg : cfg.maxSndWndCap.getD (sndState a p).maxWnd = 0 := by rw [hcap]; exact hmw
          rw [hmit, hg] at h
          have h0 : (sndState a p).una - UInt32.ofNat 0 = (sndState a p).una :=
            UInt32.sub_zero _
          by_cases hr : le32 (sndState a p).una r.seg.header.ack = true ∧
              le32 r.seg.header.ack (sndState a p).nxt = true
          · exact hr
          · exfalso
            have hrep : ackAction true (phase a p == .synReceived) (sndState a p).una
                (sndState a p).nxt 0 r.seg.header.ack = .replyAck := by
              unfold ackAction
              rw [h0]
              exact ite_eq_left ⟨rfl, hr⟩
            rw [hrep] at h
            cases h

/-- **Before any window, a processed segment's ACK lies in
[SND.UNA, SND.NXT]** (RFC 9293 sections 3.10.7.3 and 3.10.7.4; RFC 5961
section 5.2 with MAX.SND.WND uncapped and 0, our SYN unacknowledged): before
the peer's SYN only a SYN or SYN,ACK is processed, a SYN,ACK in SYN-SENT with
ISS < SEG.ACK =< SND.NXT (SND.UNA is ISS); once the peer's SYN is processed
the segment carries an ACK, and the RFC 5961 check keeps it in
[SND.UNA - 0, SND.NXT]. -/
theorem process_ack_of_wnd_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) {r : Rx}
    (hev : EventOk net cfg a (p, .received r))
    (hmit : cfg.rfc5961Ack = true) (hcap : cfg.maxSndWndCap = none)
    (hmw : (sndState a p).maxWnd = 0) (hsa : (sndState a p).synAcked = false)
    (hp : r.d.action = .process) (hiss : (sndState a p).iss.isSome = true) :
    (phase a p = .synReceived ∨ phase a p = .synchronized → r.seg.header.flags.ack = true) ∧
    (r.seg.header.flags.ack = true →
      le32 (sndState a p).una r.seg.header.ack = true ∧
        le32 r.seg.header.ack (sndState a p).nxt = true) := by
  have hro : RecvOk net cfg a p r := hev.2.2.2.2.2.2
  have hao0 := hro.2.2.2.2.2.2.2.1
  have hao : ActionOk cfg a p r := by
    split at hao0
    · rw [hp] at hao0; cases hao0
    · exact hao0
  unfold ActionOk at hao
  dsimp only at hao
  split at hao
  · rw [hp] at hao; cases hao
  cases hph : phase a p
  case start =>
    rw [hph] at hao; dsimp only at hao
    refine ⟨fun h => (by rcases h with h | h <;> cases h), fun hack => ?_⟩
    exfalso
    rw [ite_eq_left hack, hp] at hao
    split at hao <;> cases hao
  case synSent =>
    rw [hph] at hao; dsimp only at hao
    refine ⟨fun h => (by rcases h with h | h <;> cases h), fun hack => ?_⟩
    by_cases hc : r.seg.header.flags.ack = true ∧
        (le32 r.seg.header.ack ((sndState a p).iss.getD 0) = true ∨
          lt32 (sndState a p).nxt r.seg.header.ack = true)
    · exfalso
      rw [ite_eq_left hc, hp] at hao
      split at hao <;> cases hao
    · -- SYN-SENT: ISS < SEG.ACK =< SND.NXT, with SND.UNA = ISS and SND.NXT - ISS
      -- between 1 and 2^31.
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hiss
      obtain ⟨hui, hnu⟩ := ((sndOctetsInv_of_eventOk events).2.1 i hi).1 hsa
      have hfl := sndFlight_lt_half_of_eventOk events hiss
      have hA : ¬ le32 r.seg.header.ack i = true := by
        intro h
        apply hc
        refine ⟨hack, Or.inl ?_⟩
        rw [hi]
        exact h
      have hB : ¬ lt32 (sndState a p).nxt r.seg.header.ack = true :=
        fun h => hc ⟨hack, Or.inr h⟩
      rw [SendStream.le32_iff] at hA
      rw [SendStream.lt32_iff] at hB
      rw [SendStream.le32_iff, SendStream.le32_iff, hui]
      rw [hui] at hfl hnu
      rw [SendStream.u32_sub_toNat] at hA hB hfl hnu
      rw [SendStream.u32_sub_toNat, SendStream.u32_sub_toNat]
      have h1 : r.seg.header.ack.toNat < 4294967296 := r.seg.header.ack.toBitVec.isLt
      have h2 : i.toNat < 4294967296 := i.toBitVec.isLt
      have h3 : (sndState a p).nxt.toNat < 4294967296 := (sndState a p).nxt.toBitVec.isLt
      omega
  all_goals
    rw [hph] at hao
    dsimp only at hao
    have hsy : SyncedActionOk cfg a p r .process := by
      rcases hao with ⟨-, -, -, htw⟩ | hao
      · exfalso
        rcases htw with ⟨-, -, -, hre⟩ | ⟨-, hre⟩
        · unfold twReopenOk at hre
          rw [hp] at hre
          rcases hre with h | ⟨-, h⟩ <;> cases h
        · split at hre
          · unfold twReopenOk at hre
            rw [hp] at hre
            rcases hre with h | ⟨-, h⟩ <;> cases h
          · rw [hp] at hre; cases hre
      · split at hao
        · rw [hp] at hao; cases hao
        split at hao
        · rw [hp] at hao; cases hao
        split at hao
        · rwa [hp] at hao
        split at hao
        · rwa [hp] at hao
        split at hao
        · rwa [hp] at hao
        rcases hao with hao | ⟨-, -, -, -, hch⟩ | ⟨-, -, -, hao⟩
        · rw [hp] at hao; split at hao <;> cases hao
        · unfold ChallengeOk at hch
          rw [hp] at hch
          rcases hch with h | ⟨-, -, h⟩ <;> cases h
        · rwa [hp] at hao
    obtain ⟨hack, hrange⟩ := synced_process_ack_range hmit hcap hmw hsy
    exact ⟨fun _ => hack, fun _ => hrange⟩

/-- One event with no window set before or after it keeps MAX.SND.WND at 0
and our SYN unacknowledged, given that a processed ACK there lies in
[SND.UNA, SND.NXT] (which sets the window). -/
private theorem sndStep_wnd_none_step (a : Agreed) (st : SndState) (pre : List Event)
    (e : Event) (hw : st.wnd = none) (hmw : st.maxWnd = 0) (hsa : st.synAcked = false)
    (hrange : ∀ r, e = .received r → r.d.action = .process → r.seg.header.flags.ack = true →
      st.iss.isSome = true →
      le32 st.una r.seg.header.ack = true ∧ le32 r.seg.header.ack st.nxt = true)
    (h' : (sndStep a st (pre, e)).wnd = none) :
    (sndStep a st (pre, e)).maxWnd = 0 ∧ (sndStep a st (pre, e)).synAcked = false := by
  cases e with
  | sent x =>
    unfold sndStep
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact ⟨hmw, hsa⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact ⟨hmw, hsa⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact ⟨hmw, hsa⟩
      | some _ => exact ⟨hmw, hsa⟩
  | received r =>
    by_cases h1 : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
    · exfalso
      have hb : r.d.action = .process ∧ r.seg.header.flags.ack = true ∧ st.iss.isSome = true := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      obtain ⟨hle1, hle2⟩ := hrange r rfl hb.1 hb.2.1 hb.2.2
      unfold sndStep at h'
      simp [hb.1, hb.2.1, hb.2.2, hle1, hle2, hw] at h'
    · unfold sndStep at h' ⊢
      dsimp only at h' ⊢
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h' ⊢
      by_cases h2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome &&
          st.wnd.isNone) = true
      · simp [h2] at h'
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ⟨hmw, hsa⟩
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact ⟨hmw, hsa⟩

/-- **Until SND.WND is set, MAX.SND.WND is 0 and our SYN is not
acknowledged** (RFC 9293 section 3.10.7.4, fifth check, with the RFC 5961
section 5.2 ACK check and MAX.SND.WND uncapped): every processed ACK before
the first window lies in [SND.UNA, SND.NXT] (`process_ack_of_wnd_none`), and
such an ACK sets the window; only processed ACKs move MAX.SND.WND or
acknowledge our SYN. -/
theorem wnd_none_maxWnd_zero {net : Network} {cfg : LocalConfig} {a : Agreed}
    (hmit : cfg.rfc5961Ack = true) (hcap : cfg.maxSndWndCap = none) :
    ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
      (sndState a p).wnd = none →
      (sndState a p).maxWnd = 0 ∧ (sndState a p).synAcked = false := by
  refine snoc_induct (fun _ _ => ⟨rfl, rfl⟩) ?_
  intro pre ev ih hall hw'
  obtain ⟨hpre, hev⟩ := allOk_snoc hall
  rw [ZeroWindow.sndState_append] at hw' ⊢
  have hw : (sndState a pre).wnd = none := by
    cases h : (sndState a pre).wnd with
    | none => rfl
    | some _ =>
      have hs := sndStep_wnd_isSome a (sndState a pre) (pre, ev) (by simp [h])
      simp [hw'] at hs
  obtain ⟨hmw, hsa⟩ := ih hpre hw
  refine sndStep_wnd_none_step a _ pre ev hw hmw hsa ?_ hw'
  intro r he hp hack hiss
  subst he
  exact (process_ack_of_wnd_none hpre hev hmit hcap hmw hsa hp hiss).2 hack

/-- A log with our FIN has its ISS chosen. -/
theorem iss_isSome_of_ourFinSeq {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    {f : UInt32} (h : ourFinSeq p = some f) : (sndState a p).iss.isSome = true :=
  ((sndOctetsInv_of_eventOk events).2.2.2.1 f h).1

/-- A log with our FIN has SND.NXT one past the FIN. -/
theorem nxt_eq_of_ourFinSeq {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    {f : UInt32} (h : ourFinSeq p = some f) : (sndState a p).nxt = f + 1 :=
  ((sndOctetsInv_of_eventOk events).2.2.2.1 f h).2.1

end WndSet

#print axioms sndStep_wnd_isSome
#print axioms sndStep_wnd_isSome_of_range
#print axioms synced_process_ack_range
#print axioms process_ack_of_wnd_none
#print axioms wnd_none_maxWnd_zero
#print axioms iss_isSome_of_ourFinSeq
#print axioms nxt_eq_of_ourFinSeq

section Entries

variable {Message : Type} (a : Agreed)

theorem proj_snoc (l : List (Entry Message)) (e : Entry Message) :
    proj (l ++ [e]) = proj l ++ e.event?.toList := by
  cases e with
  | user t c => cases c <;> simp [proj, List.filterMap_append, Entry.event?]
  | _ => simp [proj, List.filterMap_append, Entry.event?]

theorem sentNew_snoc (l : List (Entry Message)) (e : Entry Message) :
    sentNew a (l ++ [e]) = sentNew a l + (match e with
      | .sent x _ => newOctets a (proj l) x.seg
      | _ => 0) := by
  unfold sentNew prefixes
  rw [EndpointSatisfiable.prefixesAux_append, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.nil_append]
  cases e <;> rfl

theorem sendStream_snoc (l : List (Entry Message)) (e : Entry Message) :
    sendStream (l ++ [e]) = sendStream l ++ (match e with
      | .user _ (.send d _ _) => d
      | _ => []) := by
  unfold sendStream
  rw [List.filterMap_append, List.flatten_append]
  cases e with
  | user t c => cases c <;> simp
  | _ => simp

end Entries

/-! ## Along an endpoint log -/

section Endpoint

variable {Message : Type} {a : Agreed} {net : Network} {cfg : LocalConfig}

theorem mem_prefixes_snoc {α : Type} {l : List α} {e : α} {pe : List α × α} (h : pe ∈ prefixes l) :
    pe ∈ prefixes (l ++ [e]) := by
  unfold prefixes at h ⊢
  rw [EndpointSatisfiable.prefixesAux_append]
  exact List.mem_append_left _ h

theorem iss_none_quiet {p : List Event} {e : Event} (h : (sndState a p).iss = none)
    (he : e.tx? = none) : (sndState a (p ++ [e])).iss = none := by
  rw [ZeroWindow.sndState_append]
  unfold sndStep
  cases e with
  | sent x => cases he
  | received r => simp [h]
  | _ => exact h

/-- **The log, offset by offset.** Along a correct endpoint log, before the
ISS nothing of the stream has gone out (`NoIss`), and after it SND.NXT,
SND.UNA, this side's FIN and the retransmission queue sit where `HasIss`
says, with `sentNew` new data octets sent. `V` is any property the log's
new data octets have, in the order they first went out. -/
theorem seqState (V : Nat → UInt8 → Prop) : ∀ tr : List (Entry Message), ShapeOk tr →
    (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) →
    (∀ pe ∈ prefixes tr, match pe.2 with
      | .sent x _ => streamSend a (proj pe.1) x.seg = true → ∀ i < x.seg.data.length,
          sentBefore a (proj pe.1) (x.seg.firstDataSeq + UInt32.ofNat i) = false →
          V (sentNew a pe.1 + newIndex a (proj pe.1) x.seg i) (x.seg.data.getD i 0)
      | _ => True) →
    ((sndState a (proj tr)).iss = none ∧ NoIss a (proj tr) ∧ sentNew a tr = 0) ∨
    ∃ s U, (sndState a (proj tr)).iss = some s ∧ HasIss V a (proj tr) s (sentNew a tr) U := by
  refine snoc_induct ?_ ?_
  · intro _ _ _
    have h0 : (sndState a (proj ([] : List (Entry Message)))).iss = none := by
      simp [proj, sndState, withPrefix, withPrefixAux, SndState.init]
    exact Or.inl ⟨h0, noIss_inv (net := net) (cfg := cfg) _ (by simp [proj, withPrefix, withPrefixAux]) h0,
      by simp [sentNew, prefixes, prefixesAux]⟩
  · intro l en ih hshape hev hV
    have hshapeL : ShapeOk l := fun e he => hshape e (List.mem_append_left _ he)
    have hen := hshape en (by simp)
    have hVL := fun pe hm => hV pe (mem_prefixes_snoc hm)
    have hVlast := hV (l, en) (EndpointSatisfiable.mem_prefixes_last l en)
    rw [proj_snoc] at hev ⊢
    rw [sentNew_snoc]
    cases en with
    | sent x m =>
      simp only [Entry.event?, Option.toList_some] at hev ⊢
      obtain ⟨hevL, hev1⟩ := allOk_snoc hev
      have hsend : SendOk net cfg a (proj l) x := hev1.2.2.2.2.2.2
      simp only at hVlast
      rcases ih hshapeL hevL hVL with ⟨hiss0, hn, hN⟩ | ⟨s, U, hiss, hi⟩
      · rw [hN, Nat.zero_add]
        have hka : keepAliveForm (sndState a (proj l)) x.seg = false := by
          simp [keepAliveForm, hn.synAcked]
        rcases noIss_send hn hev1 with hrst | ⟨hsyn, hrst⟩ | ⟨hsyn, hrst, -, hdata, -⟩
        · have hz : newOctets a (proj l) x.seg = 0 := by simp [newOctets, streamSend, hrst]
          have hiss' : (sndState a (proj l ++ [.sent x])).iss = none := by
            rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hiss0]
          exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hz⟩
        · right
          have hss : streamSend a (proj l) x.seg = true := by simp [streamSend, hrst, hka]
          obtain ⟨h1, h2⟩ := hasIss_first (V := V) hn hiss0 hsend hsyn hrst (fun i hi hsb => by
            have := hVlast hss i hi hsb
            rwa [hN] at this)
          exact ⟨_, 0, h1, h2⟩
        · have hz : newOctets a (proj l) x.seg = 0 := by unfold newOctets; simp [hdata]
          have hiss' : (sndState a (proj l ++ [.sent x])).iss = none := by
            rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hiss0, hka, Segment.isSyn, hsyn]
          exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hz⟩
      · right
        have hsa := synAcked_peerSyn (proj l) hevL
        refine ⟨s, U, iss_stays (proj l) (.sent x) hiss, ?_⟩
        by_cases hskip : (x.seg.header.flags.rst || keepAliveForm (sndState a (proj l)) x.seg) = true
        · exact hasIss_skip hi hskip
        · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hskip
          have hss : streamSend a (proj l) x.seg = true := by simp [streamSend, hskip.1, hskip.2]
          exact hasIss_stream hi hiss hsa hsend hskip.1 hskip.2 (hVlast hss)
    | received r m =>
      simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
      obtain ⟨hevL, -⟩ := allOk_snoc hev
      rcases ih hshapeL hevL hVL with ⟨hiss0, hn, hN⟩ | ⟨s, U, hiss, hi⟩
      · have hiss' := iss_none_quiet (e := .received r) hiss0 rfl
        exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hN⟩
      · obtain ⟨U', hi'⟩ := hasIss_received (r := r) hi hiss (sndShift_le _ hevL)
        exact Or.inr ⟨s, U', iss_stays (proj l) _ hiss, hi'⟩
    | wire e =>
      simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
      have htx : e.tx? = none := by cases e <;> first | rfl | exact False.elim hen
      have hrx : e.rx? = none := by cases e <;> first | rfl | exact False.elim hen
      obtain ⟨hevL, -⟩ := allOk_snoc hev
      rcases ih hshapeL hevL hVL with ⟨hiss0, hn, hN⟩ | ⟨s, U, hiss, hi⟩
      · have hiss' := iss_none_quiet hiss0 htx
        exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hN⟩
      · exact Or.inr ⟨s, U, iss_stays (proj l) _ hiss, hasIss_other hi htx hrx⟩
    | user t uc =>
      cases uc with
      | close =>
        simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
        obtain ⟨hevL, -⟩ := allOk_snoc hev
        rcases ih hshapeL hevL hVL with ⟨hiss0, hn, hN⟩ | ⟨s, U, hiss, hi⟩
        · have hiss' := iss_none_quiet (e := .closeRequested t) hiss0 rfl
          exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hN⟩
        · exact Or.inr ⟨s, U, iss_stays (proj l) _ hiss, hasIss_other hi rfl rfl⟩
      | _ =>
        simp only [Entry.event?, Option.toList_none, List.append_nil, Nat.add_zero] at hev ⊢
        exact ih hshapeL hev hVL
    | _ =>
      simp only [Entry.event?, Option.toList_none, List.append_nil, Nat.add_zero] at hev ⊢
      exact ih hshapeL hev hVL

/-- An entry of `prefixes` splits the log there. -/
theorem prefixes_split {α : Type} {tr q : List α} {e : α} (h : (q, e) ∈ prefixes tr) :
    ∃ rest, tr = q ++ e :: rest := by
  suffices H : ∀ (acc l : List α), (q, e) ∈ prefixesAux acc l → ∃ rest, acc ++ l = q ++ e :: rest from
    by simpa using H [] tr h
  intro acc l
  induction l generalizing acc with
  | nil => intro h; simp [prefixesAux] at h
  | cons x r ih =>
    intro h
    simp only [prefixesAux, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨r, rfl⟩
    · obtain ⟨rest, hr⟩ := ih (acc ++ [x]) h
      exact ⟨rest, by simpa using hr⟩

theorem prefixes_append {α : Type} (l m : List α) {pe : List α × α} (h : pe ∈ prefixes l) :
    pe ∈ prefixes (l ++ m) := by
  refine snoc_induct (P := fun m => pe ∈ prefixes (l ++ m)) (by simpa using h) ?_ m
  intro m e ih
  rw [← List.append_assoc]
  exact mem_prefixes_snoc ih

theorem withPrefix_append_mem {l m : List Event} {pe : List Event × Event} (h : pe ∈ withPrefix l) :
    pe ∈ withPrefix (l ++ m) := by
  unfold withPrefix at h ⊢
  rw [Progress.withPrefixAux_append_list]
  exact List.mem_append_left _ h

theorem proj_append (l m : List (Entry Message)) : proj (l ++ m) = proj l ++ proj m := by
  simp [proj, List.filterMap_append]

theorem sendStream_append (l m : List (Entry Message)) : sendStream (l ++ m) = sendStream l ++ sendStream m := by
  simp [sendStream, List.filterMap_append]

/-- Two retained octets of the queue at the same position are the same
octet of the stream. -/
theorem hasIss_same {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat}
    (hi : HasIss V a p s N U) {h₁ h₂ : SentOctet} (h1 : h₁ ∈ sentOctets a p) (h2 : h₂ ∈ sentOctets a p)
    (he : h₁.seq = h₂.seq) : ∃ m, h₁.seq = s + UInt32.ofNat (1 + m) ∧ V m h₁.value ∧ V m h₂.value := by
  obtain ⟨m1, k1, s1, n1, -, -, -, u1, b1, v1⟩ := hi.octets h₁ h1
  obtain ⟨m2, k2, s2, n2, -, -, -, u2, b2, v2⟩ := hi.octets h₂ h2
  have hspan := hi.span
  rw [s1, s2] at he
  have : 1 + m1 = 1 + m2 := by
    rcases Nat.le_total (1 + m1) (1 + m2) with h | h
    · exact pos_inj s he h (by omega)
    · exact (pos_inj s he.symm h (by omega)).symm
  refine ⟨m1, s1, v1, ?_⟩
  rw [show m1 = m2 by omega]; exact v2

/-- **SND.NXT counts the stream.** Along a correct endpoint log, once ISS
is chosen, SND.NXT is ISS + 1 plus the new data octets the log sent
(`sentNew`), plus one once this side's FIN went out, and that FIN sits at
ISS + 1 + `sentNew`. RFC 9293 §3.10.1: "Set SND.UNA to ISS, SND.NXT to
ISS+1" (RFC 9293 §3.10.1); RFC 9293 §3.4.3: "each segment is bound to as many consecutive sequence
numbers as there are octets of data and SYN or FIN flags in the segment". -/
theorem nxt_sentNew {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {tr : List (Entry Message)} (hshape : ShapeOk tr)
    (hv : ValidTrace cfgOf secret net tolPpm a (proj tr)) {s : UInt32}
    (hiss : (sndState a (proj tr)).iss = some s) :
    (sndState a (proj tr)).nxt =
      s + 1 + UInt32.ofNat (sentNew a tr) + UInt32.ofNat (ourFinSeq (proj tr)).isSome.toNat ∧
    ∀ f, ourFinSeq (proj tr) = some f → f = s + 1 + UInt32.ofNat (sentNew a tr) := by
  rcases seqState (fun _ _ => True) tr hshape hv.2.2.2.2.2.2.2.2.2.2.2 (fun pe _ => by
      cases pe.2 <;> simp) with ⟨h, -⟩ | ⟨s', U, hs', hi⟩
  · rw [hiss] at h; cases h
  · rw [hiss] at hs'
    cases hs'
    exact ⟨by rw [hi.nxt, pos_one, pos_add], fun f hf => by rw [hi.fin f hf, pos_one]⟩

/-- **The stream on the wire.** In a correct endpoint log whose new data
octets are the application's (`SendDataOk`), every data octet of every
segment of the stream this side sent, retransmissions included, sits at
sequence number ISS + 1 + m and is octet m of what the application gave
SEND (RFC 9293 §3.4: "the first data octet immediately following the
header is the lowest numbered, and the following octets are numbered
consecutively"; §3.9.1.2). -/
theorem sent_octets {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {tr : List (Entry Message)} (hshape : ShapeOk tr)
    (hv : ValidTrace cfgOf secret net tolPpm a (proj tr)) (hsd : SendDataOk a tr) {s : UInt32}
    (hiss : (sndState a (proj tr)).iss = some s) :
    ∀ pe ∈ prefixes tr, match pe.2 with
      | .sent x _ => streamSend a (proj pe.1) x.seg = true → ∀ i < x.seg.data.length,
          ∃ m, x.seg.firstDataSeq + UInt32.ofNat i = s + 1 + UInt32.ofNat m ∧
            (sendStream tr)[m]? = some (x.seg.data.getD i 0)
      | _ => True := by
  have hevAll := hv.2.2.2.2.2.2.2.2.2.2.2
  let V : Nat → UInt8 → Prop := fun m v => (sendStream tr)[m]? = some v
  have hVall : ∀ pe ∈ prefixes tr, match pe.2 with
      | .sent x _ => streamSend a (proj pe.1) x.seg = true → ∀ i < x.seg.data.length,
          sentBefore a (proj pe.1) (x.seg.firstDataSeq + UInt32.ofNat i) = false →
          V (sentNew a pe.1 + newIndex a (proj pe.1) x.seg i) (x.seg.data.getD i 0)
      | _ => True := by
    intro pe hpe
    have hd := hsd pe hpe
    obtain ⟨rest, hrest⟩ := prefixes_split hpe
    cases he : pe.2 with
    | sent x m =>
      rw [he] at hd
      simp only at hd ⊢
      intro hss i hi hsb
      have := hd hss i hi hsb
      show (sendStream tr)[_]? = _
      rw [hrest, he, sendStream_append, List.getElem?_append_left]
      · exact this
      · exact (List.getElem?_eq_some_iff.1 this).1
    | _ => trivial
  intro pe hpe
  obtain ⟨rest, hrest⟩ := prefixes_split hpe
  cases he : pe.2 with
  | sent x m =>
    simp only
    intro hss i hi
    rw [he] at hrest
    -- the log up to and with this segment
    have hq' : tr = (pe.1 ++ [.sent x m]) ++ rest := by rw [hrest]; simp
    have hshape' : ShapeOk (pe.1 ++ [.sent x m]) := fun e he' => hshape e (by rw [hq']; exact List.mem_append_left _ he')
    have hev' : ∀ q ∈ withPrefix (proj (pe.1 ++ [.sent x m])), EventOk net (cfgOf secret) a q :=
      fun q hq => hevAll q (by rw [hq', proj_append]; exact withPrefix_append_mem hq)
    have hV' := fun q hq => hVall q (by rw [hq']; exact prefixes_append _ _ hq)
    have hshapeq : ShapeOk pe.1 := fun e he' => hshape' e (List.mem_append_left _ he')
    have hevq : ∀ q ∈ withPrefix (proj pe.1), EventOk net (cfgOf secret) a q :=
      fun q hq => hev' q (by rw [proj_append]; exact withPrefix_append_mem hq)
    have hVq := fun q hq => hV' q (prefixes_append _ _ hq)
    have hprojq : proj (pe.1 ++ [.sent x m]) = proj pe.1 ++ [.sent x] := by
      rw [proj_snoc]; rfl
    rw [hprojq] at hev'
    have hev1 := (allOk_snoc hev').2
    have hsend : SendOk net (cfgOf secret) a (proj pe.1) x := hev1.2.2.2.2.2.2
    -- ISS stays once chosen
    have hissFinal : ∀ s', (sndState a (proj pe.1 ++ [.sent x])).iss = some s' → s' = s := by
      intro s' hs'
      have hle : ∀ more, (sndState a (proj pe.1 ++ [.sent x] ++ more)).iss = some s' := by
        refine snoc_induct (by simpa using hs') ?_
        intro more e ih
        rw [← List.append_assoc]; exact iss_stays _ _ ih
      have := hle (proj rest)
      rw [← hprojq, ← proj_append, ← hq', hiss] at this
      exact (Option.some.inj this).symm
    have hss' : streamSend a (proj pe.1) x.seg = true := hss
    have hka : keepAliveForm (sndState a (proj pe.1)) x.seg = false := by
      simp [streamSend] at hss'; exact hss'.2
    have hrst : x.seg.header.flags.rst = false := by
      simp [streamSend] at hss'; exact hss'.1
    have hrules := hsend.2.1
    rcases seqState V pe.1 hshapeq hevq hVq with ⟨hiss0, hn, hN⟩ | ⟨s', U, hiss', hi'⟩
    · -- before the ISS: this is the first SYN, its data the first octets of the stream
      rcases noIss_send hn hev1 with h | ⟨hsyn, -⟩ | ⟨-, -, -, hdata, -⟩
      · rw [h] at hrst; cases hrst
      · have hissx : (sndState a (proj pe.1 ++ [.sent x])).iss = some x.seg.header.seq := by
          rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hka, hiss0, Segment.isSyn, hsyn]
        have hs := hissFinal _ hissx
        have hsb : ∀ y, sentBefore a (proj pe.1) y = false := by intro y; simp [sentBefore, hn.octets]
        have hP : ∀ j < x.seg.data.length, (!sentBefore a (proj pe.1) (x.seg.firstDataSeq + UInt32.ofNat j)) =
            decide (0 ≤ j) := by intro j _; simp [hsb]
        have hidx : newIndex a (proj pe.1) x.seg i = i := by
          unfold newIndex; rw [count_new hP i (by omega)]; rfl
        have hVi := (hV' (pe.1, .sent x m) (EndpointSatisfiable.mem_prefixes_last _ _)) hss i hi (hsb _)
        rw [hN, hidx, Nat.zero_add] at hVi
        refine ⟨i, ?_, hVi⟩
        simp [Segment.firstDataSeq, hsyn, hs]
      · rw [hdata] at hi; cases hi
    · -- after it: the octet is in the queue, where `HasIss` places it
      have hs : s' = s := hissFinal s' (iss_stays _ _ hiss')
      subst hs
      rcases seqState V (pe.1 ++ [.sent x m]) hshape' (by rw [hprojq]; exact hev') hV' with
        ⟨h0, -⟩ | ⟨s2, U2, hiss2, hi2⟩
      · rw [hprojq, iss_stays _ _ hiss'] at h0; cases h0
      · rw [hprojq, iss_stays _ _ hiss'] at hiss2
        cases hiss2
        rw [hprojq] at hi2
        have hO' : sentOctets a (proj pe.1 ++ [.sent x]) = (List.range x.seg.data.length).foldl
            (octetStep x (match peerAckWindow a (proj pe.1) with
              | none => false
              | some (ak, w) => (List.range x.seg.data.length).all
                  (fun i => inRange32 ak w (x.seg.firstDataSeq + UInt32.ofNat i)))) (sentOctets a (proj pe.1)) := by
          rw [sentOctets_sent]; simp [hrst, hka]
        obtain ⟨h', hm, hseq, hval⟩ := octetStep_fold_mem x _ (sentOctets a (proj pe.1)) _ i hi
        rw [← hO'] at hm
        obtain ⟨m', kU, hsm, -, -, -, -, -, -, hVm⟩ := hi2.octets h' hm
        refine ⟨m', by rw [← hseq, hsm, pos_one], ?_⟩
        rcases hval with ⟨j, hj, hyj, hvj⟩ | ⟨h, hO, hhs, hvh⟩
        · have hji : j = i := by
            have hlen := data_le hsend
            have := congrArg UInt32.toNat hyj
            rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at this
            have hb := x.seg.firstDataSeq.toNat_lt
            omega
          rw [hji] at hvj
          rw [← hvj]; exact hVm
        · -- a retransmitted octet repeats the octet first sent there (`SendSequenceOk`)
          have hseqok := hrules.1
          unfold SendSequenceOk at hseqok
          simp only [hka, Bool.false_eq_true, ↓reduceIte] at hseqok
          have hd := ((hseqok hrst).2.1 i hi).1
          cases hf : (sentOctets a (proj pe.1)).find? (fun g => g.seq == x.seg.firstDataSeq + UInt32.ofNat i) with
          | none => exact absurd (List.find?_eq_none.1 hf h hO) (by simp [hhs])
          | some h0 =>
            rw [hf] at hd
            simp only at hd
            have hh0 := List.mem_of_find?_eq_some hf
            have hh0s : h0.seq = x.seg.firstDataSeq + UInt32.ofNat i := by
              have := List.find?_some hf; simpa using this
            obtain ⟨m1, -, v1, v2⟩ := hasIss_same hi' hO hh0 (by rw [hhs, hh0s])
            have : h.value = h0.value := by
              simp only [V] at v1 v2
              rw [v1] at v2; exact Option.some.inj v2
            rw [hd, ← this, ← hvh]
            exact hVm
  | _ => trivial

/-- A segment taken (accepted and processed) is not an <RST>: RFC 9293
§3.10.7.3, an RST in SYN-SENT resets or is dropped; §3.10.7.4, second
check, an RST resets, challenges or is dropped. -/
theorem taken_not_rst {cfg : LocalConfig} {p : List Event} {x : Rx} (h : RecvOk net cfg a p x)
    (ht : x.taken = true) : x.seg.header.flags.rst = false := by
  have hp : x.d.action = .process := by
    simp only [Rx.taken, Bool.and_eq_true, beq_iff_eq] at ht; exact ht.2
  have hact := h.2.2.2.2.2.2.2.1
  cases hr : x.seg.header.flags.rst
  · rfl
  · exfalso
    split at hact
    · rw [hp] at hact; cases hact
    · unfold ActionOk at hact
      simp only [hr, Bool.and_true] at hact
      split at hact
      · rw [hp] at hact; cases hact
      · split at hact
        · simp only [↓reduceIte, hp] at hact
          split at hact <;> cases hact
        · split at hact
          · split at hact <;> rw [hp] at hact <;> cases hact
          · simp only [↓reduceIte] at hact
            split at hact <;> rw [hp] at hact <;> cases hact
        all_goals
          rcases hact with ⟨-, -, h2, -⟩ | hact
          · exact absurd h2 (by simp)
          · have hs : ∀ act, SyncedActionOk cfg a p x act → act ≠ .process := by
              intro act hs he
              subst he
              unfold SyncedActionOk at hs
              simp only [hr, ↓reduceIte] at hs
              split at hs
              · split at hs
                · unfold ChallengeOk at hs; rcases hs with hs | ⟨-, -, hs⟩ <;> cases hs
                · cases hs
              · split at hs <;> cases hs
            split at hact
            · rw [hp] at hact; cases hact
            · split at hact
              · rw [hp] at hact; cases hact
              · split at hact
                · exact hs _ hact hp
                · split at hact
                  · exact hs _ hact hp
                  · split at hact
                    · exact hs _ hact hp
                    · rcases hact with hact | ⟨-, hrf, -⟩ | ⟨-, -, -, hact⟩
                      · rw [hp] at hact; cases hact
                      · cases hrf
                      · exact hs _ hact hp

/-- Every SYN segment this side sent carries the ISS (§3.10.1, §3.10.7.2:
"<SEQ=ISS><CTL=SYN>", "<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). -/
theorem syn_seq_iss : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
    ∀ x ∈ txs p, x.seg.header.flags.syn = true → (sndState a p).iss = some x.seg.header.seq := by
  refine snoc_induct (fun _ x hx => by simp [txs] at hx) ?_
  intro p e ih hall x hx hsyn
  obtain ⟨hpre, hev⟩ := allOk_snoc hall
  rw [Handshake.txs_snoc] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact iss_stays p e (ih hpre x hx hsyn)
  · cases e with
    | sent y =>
      simp only [Event.tx?, Option.toList_some, List.mem_singleton] at hx
      subst hx
      have hrules := hev.2.2.2.2.2.2.2.1
      have hrst : x.seg.header.flags.rst = false := by
        cases h : x.seg.header.flags.rst
        · rfl
        · rw [rst_no_syn hrules h] at hsyn; cases hsyn
      have hka : keepAliveForm (sndState a p) x.seg = false := by simp [keepAliveForm, hsyn]
      rw [ZeroWindow.sndState_append]
      unfold sndStep
      simp only [hrst, hka, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      cases hi : (sndState a p).iss with
      | none => simp [Segment.isSyn, hsyn]
      | some i =>
        have := (hrules.2.2.2.1) hsyn i hi
        simp [this]
    | _ => simp [Event.tx?] at hx

/-- A segment in the protocol log of an endpoint log whose segments are
entered with their values was sent at an entry `.sent`. -/
theorem txs_entry {tr : List (Entry Message)} (hshape : ShapeOk tr) {x : Tx} (hx : x ∈ txs (proj tr)) :
    ∃ q m, (q, Entry.sent x m) ∈ prefixes tr := by
  revert hshape hx
  refine snoc_induct (P := fun tr => ShapeOk tr → x ∈ txs (proj tr) → ∃ q m, (q, Entry.sent x m) ∈ prefixes tr)
    (fun _ hx => by simp [proj, txs] at hx) ?_ tr
  intro l e ih hshape hx
  have hshapeL : ShapeOk l := fun e' he => hshape e' (List.mem_append_left _ he)
  rw [proj_snoc] at hx
  simp only [txs, List.filterMap_append, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨q, m, hq⟩ := ih hshapeL hx
    exact ⟨q, m, mem_prefixes_snoc hq⟩
  · have hen := hshape e (by simp)
    cases e with
    | sent y m =>
      simp only [Entry.event?, Option.toList_some, List.filterMap_cons, Event.tx?, List.filterMap_nil,
        List.mem_singleton] at hx
      subst hx
      exact ⟨l, m, EndpointSatisfiable.mem_prefixes_last l _⟩
    | wire ev => cases ev <;> simp_all [Entry.event?, Event.tx?]
    | user _ uc => cases uc <;> simp [Entry.event?, Event.tx?] at hx
    | _ => simp [Entry.event?, Event.tx?] at hx

end Endpoint

#print axioms nxt_sentNew
#print axioms sent_octets
#print axioms taken_not_rst

theorem sndStep_synAcked_mono (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : st.synAcked = true) : (sndStep a st pe).synAcked = true := by
  unfold sndStep
  cases pe.2 with
  | sent t =>
    dsimp only
    split
    · exact h
    · cases st.iss with
      | none => by_cases hsyn : t.seg.isSyn <;> simp [hsyn, h]
      | some _ => exact h
  | received r =>
    dsimp only
    split
    · simp [h]
    · split <;> exact h
  | _ => exact h

theorem sndState_synAcked_append (a : Agreed) (p q : List Event)
    (h : (sndState a p).synAcked = true) : (sndState a (p ++ q)).synAcked = true := by
  induction q using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton init e ih =>
    rw [← List.append_assoc]
    rw [ZeroWindow.sndState_append]
    exact sndStep_synAcked_mono a (sndState a (p ++ init)) (p ++ init, e) ih

private theorem sndStep_syn_una (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : ∀ iss, st.iss = some iss → st.synAcked = false → st.una = iss) :
    ∀ iss, (sndStep a st pe).iss = some iss →
      (sndStep a st pe).synAcked = false → (sndStep a st pe).una = iss := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    split
    · exact h
    · cases hi : st.iss with
      | none =>
        dsimp only
        split
        · intro iss he _
          cases Option.some.inj he
          rfl
        · intro iss he _
          rw [hi] at he
          cases he
      | some old => simpa only [hi] using h
  | received r =>
    dsimp only
    split
    · intro iss hi hs
      change st.iss = some iss at hi
      have hf := Bool.or_eq_false_iff.mp hs
      have hu := h iss hi hf.1
      have ha : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
        simpa only [hi, hu, beq_self_eq_true, Bool.true_and] using hf.2
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact hu
    · split <;> exact h
  | _ => exact h

/-- Until the local SYN is acknowledged, UNA is still its initial sequence. -/
theorem sndState_una_of_syn_unacked (a : Agreed) (p : List Event) :
    ∀ iss, (sndState a p).iss = some iss →
      (sndState a p).synAcked = false → (sndState a p).una = iss := by
  induction p using List.reverseRecOn with
  | nil => intro iss hi _; cases hi
  | append_singleton init e ih =>
    rw [ZeroWindow.sndState_append]
    exact sndStep_syn_una a (sndState a init) (init, e) ih

/-- A prefix cannot have acknowledged the local SYN when the full log has not. -/
theorem sndState_syn_unacked_take (a : Agreed) (tr : List (Entry Message))
    (hsyn : (sndState a (proj tr)).synAcked = false) (k : Nat) :
    (sndState a (proj (tr.take k))).synAcked = false := by
  cases hp : (sndState a (proj (tr.take k))).synAcked with
  | false => rfl
  | true =>
    have hm := sndState_synAcked_append a (proj (tr.take k)) (proj (tr.drop k)) hp
    rw [← proj_append, List.take_append_drop, hsyn] at hm
    cases hm

/-- Before the local SYN is acknowledged, a peer window update cannot
restart its retransmission clock. Its stall time is exactly its first send. -/
theorem stalledSince_eq_transmissions_of_syn_unacked (a : Agreed)
    (tr : List (Entry Message)) (y : UInt32)
    (hsyn : (sndState a (proj tr)).synAcked = false) :
    stalledSince a tr y = (transmissions a tr y).2 := by
  apply stalledSince_eq_transmissions_of_no_una_advance
  intro i r m hi _
  have hb := sndState_syn_unacked_take a tr hsyn i
  have ha := sndState_syn_unacked_take a tr hsyn (i + 1)
  have he : proj (tr.take (i + 1)) = proj (tr.take i) ++ [.received r] := by
    rw [List.take_add_one, hi, proj_append]
    rfl
  refine ⟨?_, fun _ _ => by simp [zeroWindowRegime, hb, ha]⟩
  cases hiss : (sndState a (proj (tr.take i))).iss with
  | none =>
    rw [he, ZeroWindow.sndState_append]
    simp [sndStep, hiss]
  | some iss =>
    have hi' : (sndState a (proj (tr.take (i + 1)))).iss = some iss := by
      rw [he]
      exact iss_stays _ _ hiss
    rw [sndState_una_of_syn_unacked a _ iss hiss hb,
      sndState_una_of_syn_unacked a _ iss hi' ha]

#print axioms sndState_synAcked_append
#print axioms stalledSince_eq_transmissions_of_syn_unacked
#print axioms sndState_una_of_syn_unacked

end TcpProtoSpec.SendStream
