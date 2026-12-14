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

theorem send_rules_data_window {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} {tx : Tx} (rules : SendRules net cfg a p tx) :
    DataWindowOk a p tx.seg := by
  unfold SendRules at rules
  iterate 18 (replace rules := rules.2)
  exact rules.1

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

/-- The offset from the wire sequence number selects the positions occupied by a segment. -/
theorem occupies_toNat (s : Segment) (y : UInt32) :
    occupies s y = decide ((y - s.header.seq).toNat < s.segLen) := by
  exact inRange32_toNat s.header.seq s.segLen y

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
    (hrst : x.seg.header.flags.rst = true) : x.seg.header.flags.syn = false :=
  Handshake.rst_no_syn_of_rules h hrst

/-- A SYN this side sends has no RST. -/
theorem syn_no_rst {p : List Event} {x : Tx} (h : SendRules net cfg a p x)
    (syn : x.seg.header.flags.syn = true) : x.seg.header.flags.rst = false := by
  cases rst : x.seg.header.flags.rst
  · rfl
  · rw [rst_no_syn h rst] at syn
    cases syn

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
                split <;> (try split) <;> (try split) <;> simp_all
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
      split at h2
      · obtain ⟨_, ps, _, sc, _, he⟩ := h2
        rw [he]; exact Nat.min_le_right _ _
      · rw [h2.2]; decide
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
        simp only [Replies.retryAckForm_of_no_syn hn.syns, Bool.false_eq_true, or_false] at howed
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
    (ho : owedReplies a p = q :: rest) (hrst : x.seg.header.flags.rst = false)
    (ordinary : retryAckForm a p x.seg (q :: rest) = false) :
    owedReplies a (p ++ [.sent x]) = rest.filter (fun r => !(q.coalesces x.seg r)) := by
  rw [ResetProgress.owedReplies_append, ho]
  simp [owedStep, hrst, ordinary]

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

end Log

end TcpProtoSpec.SendStream
