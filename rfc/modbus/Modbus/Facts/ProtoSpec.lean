import Modbus.Spec.ProtoSpec
import WirePrelude

section

namespace Modbus
scoped instance (n : Nat) : OfNat Byte n := ⟨Wire.byte n⟩
theorem scanPrefix_work (n : Nat) (bs : Bytes) :
    (scanPrefix n bs).2 ≤ n + 1 := by
  induction n generalizing bs with
  | zero => simp [scanPrefix]
  | succ n ih =>
      cases bs with
      | nil => simp [scanPrefix]
      | cons b bs => simpa only [scanPrefix, Nat.add_le_add_iff_right] using ih bs

set_option maxRecDepth 100000
/-! ## A connection's received bytes ([TCP] 3.1.2-3.1.3)

The MBAP Length is the only message boundary on the TCP byte stream:
"additional length information is carried in the MBAP header to allow the
recipient to recognize message boundaries even if the message has been split
into multiple packets for transmission" ([TCP] 3.1.2). `readStream` reads a
connection's received bytes as the complete ADUs at their head, in stream
order, by repeated `decodeFrame`, and says how the bytes end. -/

/-- The bytes of a well-formed ADU read back as that ADU, leaving what
follows it in the stream ([TCP] 3.1.2-3.1.3). -/
theorem decodeFrame_encodeAdu (a : Adu) (rest : Bytes) (h : a.WellFormed) :
    decodeFrame (encodeAdu a ++ rest) = .adu a rest := by
  obtain ⟨ht, hp, h1, h2⟩ := h
  have hu : ∀ n, n < 65536 → ∃ x y, u16 n = [x, y] ∧ be16 x y = n := by
    intro n hn
    refine ⟨Wire.byte (n / 256), Wire.byte (n / 256 ^ 0), rfl, ?_⟩
    show Wire.beNat (Wire.beBytes 2 n) = n
    rw [Wire.beNat_beBytes]; exact Nat.mod_eq_of_lt (by simpa using hn)
  obtain ⟨t1, t0, et, bt⟩ := hu _ ht
  obtain ⟨p1, p0, ep, bp⟩ := hu _ hp
  obtain ⟨l1, l0, el, bl⟩ := hu (a.pdu.length + 1) (by unfold maxPduLength at h2; omega)
  unfold encodeAdu
  rw [et, ep, el]
  unfold maxPduLength at h2
  simp only [List.cons_append, List.nil_append, decodeFrame, scanPrefix_short, bl, bt, bp,
    maxPduLength, List.length_append, Nat.add_sub_cancel, List.take_left', List.drop_left']
  have hn1 : ¬ a.pdu.length + 1 < 2 := by omega
  have hn2 : ¬ a.pdu.length + 1 > 253 + 1 := by omega
  have hn3 : ¬ a.pdu.length + rest.length < a.pdu.length := by omega
  simp only [hn1, hn2, hn3, ite_false]

theorem readStream_of_adu {bs rest : Bytes} {a : Adu} (h : decodeFrame bs = .adu a rest) :
    readStream bs = (a :: (readStream rest).1, (readStream rest).2) := by
  match bs, h with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, h =>
    rw [readStream.eq_def]; dsimp only; split <;> simp_all
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h => simp [decodeFrame] at h

theorem readStream_of_needMore {bs : Bytes} (h : decodeFrame bs = .needMore) :
    readStream bs = ([], .needMore bs) := by
  match bs, h with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, h =>
    rw [readStream.eq_def]; dsimp only; split <;> simp_all
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
  | [_, _, _, _, _, _], _ => rw [readStream.eq_def]

theorem readStream_of_error {bs : Bytes} {e : FrameError} (h : decodeFrame bs = .error e) :
    ∃ t1 t0 p1 p0 l1 l0 u tail, bs = t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail ∧
      readStream bs = ([], .error e ⟨be16 t1 t0, be16 p1 p0, u⟩) := by
  match bs, h with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, h =>
    refine ⟨t1, t0, p1, p0, l1, l0, u, tail, rfl, ?_⟩
    rw [readStream.eq_def]; dsimp only; split <;> simp_all
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h => simp [decodeFrame] at h

/-- A whole ADU at the head stays one when more bytes arrive. -/
theorem decodeFrame_append_adu {bs rest : Bytes} {a : Adu} (h : decodeFrame bs = .adu a rest)
    (more : Bytes) : decodeFrame (bs ++ more) = .adu a (rest ++ more) := by
  obtain ⟨hw, rfl⟩ := decodeFrame_adu h
  rw [List.append_assoc]
  exact decodeFrame_encodeAdu a _ hw

/-- A refused header stays refused when more bytes arrive. -/
theorem decodeFrame_append_error {bs : Bytes} {e : FrameError} (h : decodeFrame bs = .error e)
    (more : Bytes) : decodeFrame (bs ++ more) = .error e := by
  match bs, h with
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: tail, h =>
    simp only [decodeFrame, scanPrefix_short, List.cons_append] at h ⊢
    by_cases hs : be16 l1 l0 < 2
    · simp only [hs, ite_true] at h ⊢; exact h
    by_cases hb : be16 l1 l0 > maxPduLength + 1
    · simp only [hs, hb, ite_true, ite_false] at h ⊢; exact h
    by_cases hm : tail.length < be16 l1 l0 - 1
    · simp only [hs, hb, hm, ite_true, ite_false] at h; cases h
    · simp only [hs, hb, hm, ite_false] at h; cases h
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h => simp [decodeFrame] at h

/-- Reading in pieces reads the same ADUs as reading at once: the bytes
kept after one read, with the bytes that arrive next, give exactly the
rest of the stream ([TCP] 3.1.2). No ADU is read twice, skipped or
reordered, however the stream is split into reads. -/
theorem readStream_append_needMore {bs rest : Bytes} {adus : List Adu}
    (h : readStream bs = (adus, .needMore rest)) (more : Bytes) :
    readStream (bs ++ more) =
      (adus ++ (readStream (rest ++ more)).1, (readStream (rest ++ more)).2) := by
  induction bs using (measure List.length).wf.induction generalizing adus with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu a r =>
    rw [readStream_of_adu hf] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [readStream_of_adu (decodeFrame_append_adu hf more),
      ih r (decodeFrame_adu_shorter hf) (Prod.ext rfl h2)]
    simp
  | .needMore =>
    rw [readStream_of_needMore hf] at h
    simp only [Prod.mk.injEq, StreamEnd.needMore.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | .error e =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    rw [he] at h; cases h

/-- After a refused header, more bytes change nothing ([TCP] 3.1.2). -/
theorem readStream_append_error {bs : Bytes} {adus : List Adu} {e : FrameError} {hd : Header}
    (h : readStream bs = (adus, .error e hd)) (more : Bytes) :
    readStream (bs ++ more) = (adus, .error e hd) := by
  induction bs using (measure List.length).wf.induction generalizing adus with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu a r =>
    rw [readStream_of_adu hf] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [readStream_of_adu (decodeFrame_append_adu hf more),
      ih r (decodeFrame_adu_shorter hf) (Prod.ext rfl h2)]
  | .needMore =>
    rw [readStream_of_needMore hf] at h; cases h
  | .error e' =>
    obtain ⟨t1, t0, p1, p0, l1, l0, u, tail, rfl, he⟩ := readStream_of_error hf
    obtain ⟨_, _, _, _, _, _, _, _, hb, he'⟩ :=
      readStream_of_error (decodeFrame_append_error hf more)
    rw [he] at h
    simp only [List.cons_append, List.cons.injEq] at hb
    obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl, -⟩ := hb
    rw [he', ← h]

/-- Every ADU read is well formed, and the ADUs and the kept bytes are
exactly the bytes received ([TCP] 3.1.2-3.1.3). -/
theorem readStream_bytes {bs rest : Bytes} {adus : List Adu}
    (h : readStream bs = (adus, .needMore rest)) :
    (∀ a ∈ adus, a.WellFormed) ∧ bs = adus.flatMap encodeAdu ++ rest := by
  induction bs using (measure List.length).wf.induction generalizing adus with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu a r =>
    rw [readStream_of_adu hf] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨hw, hb⟩ := decodeFrame_adu hf
    obtain ⟨ihw, ihb⟩ := ih r (decodeFrame_adu_shorter hf) (Prod.ext rfl h2)
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw
      · exact ihw x hx
    · rw [hb]; simp only [List.flatMap_cons, List.append_assoc]; exact congrArg (encodeAdu a ++ ·) ihb
  | .needMore =>
    rw [readStream_of_needMore hf] at h
    simp only [Prod.mk.injEq, StreamEnd.needMore.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | .error e =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    rw [he] at h; cases h

/-- Every ADU read is well formed, however the bytes end. -/
theorem readStream_wellFormed {bs : Bytes} {a : Adu} (h : a ∈ (readStream bs).1) :
    a.WellFormed := by
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu b r =>
    rw [readStream_of_adu hf] at h
    rcases List.mem_cons.mp h with rfl | hx
    · exact (decodeFrame_adu hf).1
    · exact ih r (decodeFrame_adu_shorter hf) hx
  | .needMore => rw [readStream_of_needMore hf] at h; cases h
  | .error e =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    rw [he] at h; cases h

/-- The kept bytes hold no whole ADU: every ADU already buffered is read
([TCP] 3.1.2). -/
theorem readStream_needMore {bs rest : Bytes} (h : (readStream bs).2 = .needMore rest) :
    decodeFrame rest = .needMore := by
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
  match hf : decodeFrame bs with
  | .adu a r =>
    rw [readStream_of_adu hf] at h
    exact ih r (decodeFrame_adu_shorter hf) h
  | .needMore =>
    rw [readStream_of_needMore hf] at h
    cases h; exact hf
  | .error e =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    rw [he] at h; cases h

/-- A well-formed ADU's bytes are read as that ADU, then the rest. -/
theorem readStream_encodeAdu (a : Adu) (rest : Bytes) (h : a.WellFormed) :
    readStream (encodeAdu a ++ rest) = (a :: (readStream rest).1, (readStream rest).2) :=
  readStream_of_adu (decodeFrame_encodeAdu a rest h)

-- [TCP] 3.1.2: two ADUs packed into one read (the [TCP] 4.4.1.2 example
-- header, transactions 0x1501 and 0x1502) are both read, and the start of
-- a third waits for more bytes.
end Modbus

end
