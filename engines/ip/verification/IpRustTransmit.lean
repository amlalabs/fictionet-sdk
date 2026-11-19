import IpRustSendable4
import IpRustTick

/-! # Queueing a datagram: the history leaves of `transmit`

`transmit` (`src/send.rs`) keeps, with discovery on, the prefix of each
sent packet a quote can cover (`IpSpec.Machine.record`). `kept_charge_spec`:
the charge it reserves is the spec's storage of that prefix.
`sent_prefix_spec`: the row it keeps holds exactly that prefix, the time
and the family, inside its buffer. `oldest_sent_charge_spec`: the charge it
frees when the history is full is the spec's storage of the oldest row. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section History

variable {B : Type} (bytes : B → List U8)

theorem frameBytes_length (f : engine.Frame B) (hin : FrameIn bytes f) :
    (frameBytes bytes f).length = f.head_len.val + (held bytes f.body).length := by
  have : f.head.val.length = 72 := f.head.property
  simp only [frameBytes, octets, List.length_append, List.length_map, List.length_take]
  have := hin.1
  omega

/-- The prefix a quote can cover of a frame whose header is at most 72
octets: the header and the first `room - header` octets of the body. -/
theorem frameBytes_take (f : engine.Frame B) (hin : FrameIn bytes f) (room : Nat)
    (big : 72 ≤ room) :
    (frameBytes bytes f).take room =
      octets (f.head.val.take f.head_len.val) ++ (held bytes f.body).take (room - f.head_len.val) := by
  have : f.head.val.length = 72 := f.head.property
  have h72 := hin.1
  have hl : (octets (f.head.val.take f.head_len.val)).length = f.head_len.val := by
    simp only [octets, List.length_map, List.length_take]; have := hin.1; omega
  rw [frameBytes, List.take_append, hl,
    List.take_of_length_le (l := octets (f.head.val.take f.head_len.val)) (by rw [hl]; omega)]

theorem kept_charge_spec (inst : core.convert.AsRef B (Slice U8)) (f : engine.Frame B)
    (hin : FrameIn bytes f) (ipv6 : Bool) :
    ∃ c, send.kept_charge inst f ipv6 = ok c ∧
      c.val = 1 + ((frameBytes bytes f).take (IpSpec.quoteRoom ipv6)).length := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst f.body hin.2
  have h72 := hin.1
  have hcast : (UScalar.cast .U64 f.head_len).val = f.head_len.val := by
    have : f.head_len.val < 2 ^ 8 := by scalar_tac
    simp [UScalar.cast_val_eq]; omega
  have flen := frameBytes_length bytes f hin
  obtain ⟨room, hroom, roomv⟩ : ∃ room : U64,
      (if ipv6 then ok 1232#u64 else ok 548#u64 : Result U64) = ok room ∧
        room.val = IpSpec.quoteRoom ipv6 := by
    cases ipv6 <;> exact ⟨_, rfl, rfl⟩
  have gt : room > UScalar.cast .U64 f.head_len := by
    apply (UScalar.lt_equiv _ _).mpr
    rw [hcast, roomv]; unfold IpSpec.quoteRoom; split <;> omega
  obtain ⟨br, hbr, hbrv⟩ := ok_of_spec (U64.sub_spec (x := room) (y := UScalar.cast .U64 f.head_len)
    (by rw [hcast, roomv]; unfold IpSpec.quoteRoom; split <;> omega))
  obtain ⟨kept, hkept, hkv⟩ : ∃ kept : U64,
      (if n < br then ok n else ok br : Result U64) = ok kept ∧ kept.val = min n.val br.val := by
    by_cases c : n < br
    · have := (UScalar.lt_equiv _ _).mp c
      exact ⟨n, by simp [c], by omega⟩
    · have : ¬ n.val < br.val := fun h => c ((UScalar.lt_equiv _ _).mpr h)
      exact ⟨br, by simp [c], by omega⟩
  obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := UScalar.cast .U64 f.head_len)
    (by rw [hcast]; scalar_tac))
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (U64.add_spec (x := a) (y := kept) (by
    have h1 : (1#u64 : U64).val = 1 := rfl
    have kb : kept.val ≤ room.val := by have := hbrv.1; omega
    have rb : room.val ≤ 1232 := by rw [roomv]; unfold IpSpec.quoteRoom; split <;> omega
    rw [hav, hcast, h1]; scalar_tac))
  refine ⟨c, ?_, ?_⟩
  · unfold send.kept_charge
    simp only [hroom, lift, bind_ok, gt, ↓reduceIte, hbr, hn, hkept, ha, hc]
  · have h1 : (1#u64 : U64).val = 1 := rfl
    rw [hcv, hav, hcast, h1, hkv, hbrv.1, hcast, roomv, hnv, List.length_take, flen]
    unfold IpSpec.quoteRoom; split <;> omega

theorem held_take (h : types.Held B) (k : Nat) (hk : k ≤ h.span.end.val - h.span.start.val) :
    (held bytes h).take k = octets (((bytes h.buf).drop h.span.start.val).take k) := by
  simp only [held, octets, ← List.map_take, List.take_take]
  congr 2
  omega

theorem cast8_usize (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : x.val < 2 ^ 8 := by scalar_tac
  have nb : 8 ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp_all
  have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) nb
  omega

/-- The row `transmit` keeps for a frame: the prefix a quote can cover
(`IpSpec.quoteRoom`), the family and the time it was sent, inside its
buffer. -/
theorem sent_prefix_spec {Draft : Type} {draft : Draft → List U8} (inst : buffer.Buffer B Draft)
    (laws : BufferLaws bytes inst draft) (f : engine.Frame B) (hin : FrameIn bytes f)
    (ipv6 : Bool) (at_ : U64) :
    ∃ p, send.sent_prefix inst f ipv6 at_ = ok p ∧ SentIn bytes p ∧ p.at = at_ ∧
      p.ipv6 = ipv6 ∧ sentBytes bytes p = (frameBytes bytes f).take (IpSpec.quoteRoom ipv6) := by
  obtain ⟨h72, hs, he⟩ := hin
  have hcast := cast8_usize f.head_len
  obtain ⟨room, hroom, roomv⟩ : ∃ room : Usize,
      (if ipv6 then ok 1232#usize else ok 548#usize : Result Usize) = ok room ∧
        room.val = IpSpec.quoteRoom ipv6 := by
    cases ipv6 <;> exact ⟨_, rfl, rfl⟩
  have rbig : 548 ≤ room.val := by rw [roomv]; unfold IpSpec.quoteRoom; split <;> omega
  have rsmall : room.val ≤ 1232 := by rw [roomv]; unfold IpSpec.quoteRoom; split <;> omega
  have gt : room > UScalar.cast .Usize f.head_len :=
    (UScalar.lt_equiv _ _).mpr (by rw [hcast]; omega)
  obtain ⟨br, hbr, hbrv⟩ := ok_of_spec (Usize.sub_spec (x := room)
    (y := UScalar.cast .Usize f.head_len) (by rw [hcast]; omega))
  have brv : br.val = room.val - f.head_len.val := by rw [hbrv.1, hcast]
  obtain ⟨len, hlen, lenv⟩ : ∃ len : Usize,
      (if f.body.span.end > f.body.span.start then f.body.span.end - f.body.span.start
        else ok 0#usize) = ok len ∧ len.val = f.body.span.end.val - f.body.span.start.val := by
    by_cases c : f.body.span.end > f.body.span.start
    · obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := f.body.span.end)
        (y := f.body.span.start) hs)
      exact ⟨d, by simp [c, hd], hdv.1⟩
    · have : ¬ f.body.span.start.val < f.body.span.end.val := fun h =>
        c ((UScalar.lt_equiv _ _).mpr h)
      exact ⟨0#usize, by simp [c], by simp; omega⟩
  obtain ⟨kept, hkept, kv⟩ : ∃ kept : Usize,
      (if len < br then ok len else ok br : Result Usize) = ok kept ∧
        kept.val = min len.val br.val := by
    by_cases c : len < br
    · have := (UScalar.lt_equiv _ _).mp c
      exact ⟨len, by simp [c], by omega⟩
    · have : ¬ len.val < br.val := fun h => c ((UScalar.lt_equiv _ _).mpr h)
      exact ⟨br, by simp [c], by omega⟩
  have kl : kept.val ≤ len.val := by omega
  obtain ⟨all, hall, hv⟩ := laws.read f.body.buf
  have alen : all.length = (bytes f.body.buf).length := by rw [Slice.length, hv]
  have bodyLen : (held bytes f.body).length = len.val := by
    rw [held_length bytes f.body ⟨hs, he⟩, lenv]
  -- What the row keeps: the first `kept` octets of the body.
  have keep : (frameBytes bytes f).take (IpSpec.quoteRoom ipv6) =
      octets (f.head.val.take f.head_len.val) ++
        octets (((bytes f.body.buf).drop f.body.span.start.val).take kept.val) := by
    rw [frameBytes_take bytes f ⟨h72, hs, he⟩ _ (by omega), ← roomv, ← brv,
      ← held_take bytes f.body kept.val (by omega)]
    congr 1
    rcases Nat.le_total len.val br.val with c | c
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    · congr 1; omega
  obtain ⟨e1, he1, he1v⟩ := ok_of_spec (Usize.add_spec (x := f.body.span.start) (y := kept)
    (by scalar_tac))
  unfold send.sent_prefix
  simp only [hroom, lift, bind_ok, gt, ↓reduceIte, hbr, hlen, hkept, hall]
  by_cases whole : Slice.len all = kept
  · have wv : all.length = kept.val := by rw [← whole, Slice.len_val]
    obtain ⟨t, ht, htv⟩ := laws.clone f.body.buf
    simp only [whole, ↓reduceIte, ht, he1, bind_ok]
    refine ⟨_, rfl, ⟨by simpa using h72, ?_⟩, rfl, rfl, ?_⟩
    · simp only [HeldIn, htv, he1v]; omega
    · rw [keep, sentBytes]
      congr 1
      simp only [held, htv, he1v, Nat.add_sub_cancel_left]
  · obtain ⟨d, hd, hdv⟩ := laws.fresh kept (by unfold maxDraft; omega)
    obtain ⟨sl, hsl, hslv⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := f.body.span.start, «end» := e1 } all (by simp [he1v])
        (by simp [he1v, alen]; omega))
    have slv : sl.val = ((bytes f.body.buf).drop f.body.span.start.val).take kept.val := by
      rw [hslv.1]
      simp [List.slice, he1v, hv]
    have sll : sl.length = kept.val := by
      rw [Slice.length, slv]; simp; omega
    obtain ⟨d', hd', hd'v⟩ := laws.write d 0#usize sl (by simp [hdv, sll])
    obtain ⟨t, ht, htv⟩ := laws.finish d'
    simp only [whole, ↓reduceIte, hd, he1, core.slice.index.Slice.index,
      hsl, hd', ht, bind_ok]
    have tv : bytes t = sl.val := by
      rw [htv, hd'v, hdv]
      have : sl.val.length = kept.val := sll
      simp [this]
    refine ⟨_, rfl, ⟨by simpa using h72, ?_⟩, rfl, rfl, ?_⟩
    · simp only [HeldIn, tv]
      have : sl.val.length = kept.val := sll
      simp [this]
    · rw [keep, sentBytes]
      congr 1
      simp only [held, tv, slv]
      simp [List.take_take]

theorem sent_le_storage (m : IpSpec.Machine) :
    IpSpec.storageList (fun p => p.bytes.length) m.sent ≤ m.storage := by
  unfold IpSpec.Machine.storage
  omega

/-- The charge `transmit` frees when the history is full: the spec's
storage of the oldest row, none when the history is empty. -/
theorem oldest_sent_charge_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ xs, DequeProofs.Holds s.sent xs ∧
      m.sent = xs.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
      ∃ c, send.Ip.oldest_sent_charge inst s = ok c ∧
        c.val = (match xs with | [] => 0 | p :: _ => 1 + (sentBytes bytes p).length) := by
  obtain ⟨xs, h, hm, -, hin, -⟩ := rel.sent
  refine ⟨xs, h, hm, ?_⟩
  unfold send.Ip.oldest_sent_charge
  rw [DequeProofs.get_spec _ _ h, bind_ok]
  cases xs with
  | nil => exact ⟨0#u64, rfl, rfl⟩
  | cons p rest =>
    have bound : 1 + (sentBytes bytes p).length ≤ s.storage.val := by
      have := sent_le_storage m
      rw [hm, rel.storage] at this
      simp only [List.map_cons, IpSpec.storageList, Admission.charge, sentRow, List.sum_cons] at this
      omega
    obtain ⟨c, hc, hcv⟩ := sent_storage_spec bytes inst.coreconvertAsRefSelfSliceU8Inst p
      (hin p (by simp)) (by scalar_tac)
    exact ⟨c, by simpa using hc, hcv⟩

end History

end IpRust

#print axioms IpRust.kept_charge_spec
#print axioms IpRust.sent_prefix_spec
#print axioms IpRust.oldest_sent_charge_spec
