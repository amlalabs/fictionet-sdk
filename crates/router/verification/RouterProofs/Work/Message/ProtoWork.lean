import CoreProofs.Lemmas.CountedBound
import CodecWork.Blocks
import IpWork.FixedMessageWork
import FictionetProtoIpCounted.icmp_be16
import FictionetProtoIpCounted.icmp_valid_v4_quote
import FictionetProtoIpCounted.icmp_reportable_v4_bad_ihl
import FictionetProtoIpCounted.icmp_valid_v4_data
import FictionetProtoIpCounted.icmp_kind_and_code
import FictionetProtoIpCounted.icmp_check_sent_code
import FictionetProtoIpCounted.icmp_check_next_hop_mtu
import FictionetProtoIpCounted.icmp_sent_length
import FictionetProtoIpCounted.icmp_encode_v4
import FictionetProtoIpCounted.icmp_encode_v6
import FictionetCodecCounted.emit_room
import FictionetCodecCounted.emit_PutBytes_Insts_Fictionet_codecEmitEmit_emit
import FictionetProtoLinkCounted.ndp_PutMessage_Insts_Fictionet_codecEmitEmit_emit
import RouterProofs.Work.Header.ProtoWork

/-! # Work bounds for ICMP encoding and NDP emission helpers -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.Message

private theorem checksum_internet_div3 (bytes : Slice U8) :
    Bounded (fictionet_codec.Counted.checksum.internet bytes) (bytes.length / 3 + 130) := by
  unfold fictionet_codec.Counted.checksum.internet
  bound_done_split

private theorem icmp_seal4_div3 (message : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.seal4 message) (message.length / 3 + 145) := by
  unfold fictionet_proto_ip.Counted.icmp.seal4
  refine (Bounded.bind_tick (K := message.length / 3 + 144) ?_).mono (by omega)
  apply Bounded.ite_same
  · intro _; exact Bounded.pure_le _ _
  · intro _
    refine (Bounded.bind_dep (K₁ := 4) (K₂ := message.length / 3 + 134)
      (fictionet_proto_ip.Counted.icmp.put16.work message 2#usize 0#u16) ?_).mono (by omega)
    intro message1 _ hput
    have hlen : message1.length = message.length :=
      fictionet_proto_ip.Counted.icmp.put16_length message 2#usize 0#u16 message1 _ hput
    refine (Bounded.bind (K₁ := message.length / 3 + 130) (K₂ := 4)
      ((checksum_internet_div3 message1).mono (by omega))
      fun sum => ?_).mono (by omega)
    exact (Bounded.bind (K₁ := 4) (K₂ := 0)
      (fictionet_proto_ip.Counted.icmp.put16.work message1 2#usize sum)
      fun _ => Bounded.pure _).mono (by omega)

theorem icmp_seal4_tight (message : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.seal4 message) (message.length + 145) :=
  (icmp_seal4_div3 message).mono (by omega)

private theorem checksum_internet_take_div3 (self : fictionet_codec.checksum.Internet)
    (bytes : Slice U8) (how : fictionet_codec.checksum.Run) :
    Bounded (fictionet_codec.Counted.checksum.Internet.take self bytes how)
      (bytes.length / 3 + 130) := by
  have htot : ∀ rest : Slice U8,
      Bounded (fictionet_codec.Counted.checksum.total_le rest how) (rest.length / 3 + 115) := by
    intro rest
    unfold fictionet_codec.Counted.checksum.total_le
    cases how with
    | Short =>
      have hss : 1 + fictionet_codec.Counted.checksum.sum_short.cost ≤ 115 := by decide
      exact (Bounded.bind_tick (fictionet_codec.Counted.checksum.sum_short.bounded rest)).mono
        (by omega)
    | Blocks =>
      exact (Bounded.bind_tick (fictionet_codec.Counted.checksum.total_blocks.work rest)).mono
        (by omega)
  have hconst :
      1 + (fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost +
        (115 + (fictionet_codec.Counted.checksum.fold_to_16.cost +
          (fictionet_codec.Counted.checksum.swapped.cost +
            (fictionet_codec.Counted.checksum.add.cost +
              fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost)))))
        ≤ 130 := by decide
  unfold fictionet_codec.Counted.checksum.Internet.take
  refine (Bounded.bind_tick
    (K := fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost +
      (bytes.length / 3 + 115 +
        (fictionet_codec.Counted.checksum.fold_to_16.cost +
          (fictionet_codec.Counted.checksum.swapped.cost +
            (fictionet_codec.Counted.checksum.add.cost +
              fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost)))))
    ?_).mono (by omega)
  refine Bounded.bind
    (K₁ := fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost)
    (K₂ := bytes.length / 3 + 115 +
      (fictionet_codec.Counted.checksum.fold_to_16.cost +
        (fictionet_codec.Counted.checksum.swapped.cost +
          (fictionet_codec.Counted.checksum.add.cost +
            fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost)))) ?_ ?_
  · apply Bounded.ite_same
    · intro _
      refine Bounded.bind_lift fun o _ => ?_
      cases o with
      | none => exact Bounded.pure_le _ _
      | some byte =>
        exact (Bounded.bind (K₂ := 0)
          (fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.bounded self byte)
          fun _ => Bounded.pure _).mono (by omega)
    · intro _; exact Bounded.pure_le _ _
  · rintro ⟨self1, _⟩
    refine Bounded.bind_lift fun rest hrest => ?_
    have hrest_le : rest.length ≤ bytes.length := by
      have := Counted.len_index_range_from hrest; omega
    refine Bounded.bind ((htot rest).mono (by omega : rest.length / 3 + 115 ≤ bytes.length / 3 + 115))
      fun i => ?_
    refine Bounded.bind (fictionet_codec.Counted.checksum.fold_to_16.bounded i) fun i1 => ?_
    refine Bounded.bind (fictionet_codec.Counted.checksum.swapped.bounded i1) fun i2 => ?_
    refine Bounded.bind (fictionet_codec.Counted.checksum.add.bounded self1.sum i2) fun i3 => ?_
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun o _ => ?_
    refine (Bounded.bind (K₂ := 0)
      (K₁ := fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost)
      ?_ fun _ => Bounded.pure _).mono (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some byte =>
      exact fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.bounded
        { self1 with sum := i3 } byte

private theorem checksum_internet_run_div3 (self : fictionet_codec.checksum.Internet)
    (bytes : Slice U8) :
    Bounded (fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
      self bytes) (bytes.length / 3 + 135) := by
  unfold fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
    fictionet_codec.Counted.checksum.Internet.take_long
  refine (Bounded.bind_tick (K := bytes.length / 3 + 134) ?_).mono (by omega)
  apply Bounded.ite_same
  · intro _; exact (checksum_internet_take_div3 self bytes .Short).mono (by omega)
  · intro _
    exact (Bounded.bind_tick (checksum_internet_take_div3 self bytes .Blocks)).mono (by omega)

private theorem icmp_checksum6_div3 (src dst : U128) (bytes : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.checksum6 src dst bytes)
      (bytes.length / 3 + 150) := by
  have hconst :
      1 + (fictionet_proto_ip.Counted.icmp.pseudo6.cost +
        (135 + fictionet_codec.Counted.checksum.Internet.value.cost)) ≤ 150 := by decide
  unfold fictionet_proto_ip.Counted.icmp.checksum6
  refine (Bounded.bind_tick
    (K := fictionet_proto_ip.Counted.icmp.pseudo6.cost +
      ((bytes.length / 3 + 135) + fictionet_codec.Counted.checksum.Internet.value.cost))
    ?_).mono (by omega)
  refine Bounded.bind_lift fun i1 _ => ?_
  refine Bounded.bind (fictionet_proto_ip.Counted.icmp.pseudo6.bounded src dst i1) fun sum => ?_
  refine Bounded.bind (checksum_internet_run_div3 sum bytes) fun ⟨_, sum1⟩ => ?_
  exact fictionet_codec.Counted.checksum.Internet.value.bounded sum1

private theorem icmp_seal6_div3 (src dst : U128) (message : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.seal6 src dst message) (message.length / 3 + 170) := by
  unfold fictionet_proto_ip.Counted.icmp.seal6
  refine (Bounded.bind_tick (K := message.length / 3 + 169) ?_).mono (by omega)
  apply Bounded.ite_same
  · intro _; exact Bounded.pure_le _ _
  · intro _
    refine (Bounded.bind_dep (K₁ := 4) (K₂ := message.length / 3 + 154)
      (fictionet_proto_ip.Counted.icmp.put16.work message 2#usize 0#u16) ?_).mono (by omega)
    intro message1 _ hput
    have hlen : message1.length = message.length :=
      fictionet_proto_ip.Counted.icmp.put16_length message 2#usize 0#u16 message1 _ hput
    refine (Bounded.bind (K₁ := message.length / 3 + 150) (K₂ := 4)
      ((icmp_checksum6_div3 src dst message1).mono (by omega))
      fun sum => ?_).mono (by omega)
    exact (Bounded.bind (K₁ := 4) (K₂ := 0)
      (fictionet_proto_ip.Counted.icmp.put16.work message1 2#usize sum)
      fun _ => Bounded.pure _).mono (by omega)

theorem icmp_seal6_tight (src dst : U128) (message : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.seal6 src dst message) (message.length + 170) :=
  (icmp_seal6_div3 src dst message).mono (by omega)

theorem icmp_reportable_v4_bad_ihl_work (quote : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.reportable_v4_bad_ihl quote)
      (fictionet_proto_ip.Counted.icmp.be16.cost + 150) := by
  have hidx_to := @Counted.len_index_range_to U8
  have hcs := RouterProofs.Work.Header.checksum_internet_tight
  unfold fictionet_proto_ip.Counted.icmp.reportable_v4_bad_ihl
  bound_done_split

theorem icmp_valid_v4_data_work (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.valid_v4_data msg data)
      (fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
       fictionet_proto_ip.Counted.icmp.be16.cost + 160) := by
  have hr := icmp_reportable_v4_bad_ihl_work data
  unfold fictionet_proto_ip.Counted.icmp.valid_v4_data
  bound_done_split

theorem icmp_encode_v4_work (msg : fictionet_proto_ip.icmp.Message) (data out : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.encode_v4 msg data out)
      (fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
       fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
       fictionet_proto_ip.Counted.icmp.check_next_hop_mtu.cost +
       fictionet_proto_ip.Counted.icmp.sent_length.cost +
       fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
       fictionet_proto_ip.Counted.icmp.be16.cost + 420 + out.length + out.length / 3) := by
  unfold fictionet_proto_ip.Counted.icmp.encode_v4
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.kind_and_code.bounded msg)
    (fun p0 _ _ => ?_) (by omega)
  rcases p0 with ⟨family, kind, code⟩; dsimp only
  cases family with
  | V6 => exact Bounded.pure_le _ _
  | V4 =>
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.check_sent_code.bounded _ kind code)
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_lift fun cf _ => ?_
    cases cf with
    | Break _ => refine Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
    | Continue _ =>
      refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.check_next_hop_mtu.bounded msg)
        (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun cf1 _ => ?_
      cases cf1 with
      | Break _ => refine Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
      | Continue _ =>
        refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.sent_length.bounded msg)
          (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun cf2 _ => ?_
        cases cf2 with
        | Break _ => refine Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
        | Continue _ =>
          refine Bounded.bind_sub (icmp_valid_v4_data_work msg data) (fun _ _ _ => ?_) (by omega)
          apply Bounded.ite_same
          · intro _
            apply Bounded.ite_same
            · intro _; exact Bounded.pure_le _ _
            · intro _
              refine Bounded.bind_lift fun _ _ => ?_
              apply Bounded.ite_same
              · intro _; exact Bounded.pure_le _ _
              · intro _
                refine Bounded.bind_lift fun _ _ => ?_
                refine Bounded.bind_lift fun p1 hp1 => ?_
                rcases p1 with ⟨s, index_mut_back⟩; dsimp only
                have hback0 : ∀ x, (index_mut_back x).length = out.length :=
                  (Counted.len_index_mut_range_to hp1).2.2
                refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.write.work _ s)
                  (fun p2 _ _ => ?_) (by omega)
                rcases p2 with ⟨_, s1⟩; dsimp only
                refine Bounded.bind_lift fun cf3 _ => ?_
                cases cf3 with
                | Break _ => refine Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
                | Continue _ =>
                  refine Bounded.bind_lift fun p3 hp3 => ?_
                  rcases p3 with ⟨s2, index_mut_back1⟩; dsimp only
                  have hs2_le : s2.length ≤ out.length := by
                    have := Counted.len_le_index_mut_range hp3
                    rw [hback0 s1] at this; exact this
                  have hback1 : ∀ x, (index_mut_back1 x).length = out.length := fun x => by
                    rw [(Counted.len_index_mut_range hp3).2.2 x, hback0 s1]
                  refine Bounded.bind_sub
                    (Bounded.copy_from_slice_le core.marker.CopyU8 s2 data hs2_le)
                    (fun s3 _ _ => ?_) (by omega)
                  refine Bounded.bind_lift fun p4 hp4 => ?_
                  rcases p4 with ⟨s4, _⟩; dsimp only
                  have hs4_le : s4.length ≤ out.length := by
                    have := Counted.len_le_index_mut_range_to hp4
                    rw [hback1 s3] at this; exact this
                  refine Bounded.bind_sub
                    ((icmp_seal4_div3 s4).mono (by omega : s4.length / 3 + 145 ≤ out.length / 3 + 145))
                    (fun p5 _ _ => ?_) (by omega)
                  rcases p5 with ⟨_, _⟩; dsimp only
                  exact Bounded.pure_le _ _
          · intro _; exact Bounded.pure_le _ _

theorem icmp_encode_v6_work (src dst : U128) (msg : fictionet_proto_ip.icmp.Message)
    (data out : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.encode_v6 src dst msg data out)
      (fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
       fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
       fictionet_proto_ip.Counted.icmp.sent_length.cost + 300 + out.length + out.length / 3) := by
  unfold fictionet_proto_ip.Counted.icmp.encode_v6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.kind_and_code.bounded msg)
    (fun p0 _ _ => ?_) (by omega)
  rcases p0 with ⟨family, kind, code⟩; dsimp only
  cases family with
  | V4 => exact Bounded.pure_le _ _
  | V6 =>
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.check_sent_code.bounded _ kind code)
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_lift fun cf _ => ?_
    cases cf with
    | Break _ => refine Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
    | Continue _ =>
      refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.sent_length.bounded msg)
        (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun cf1 _ => ?_
      cases cf1 with
      | Break _ => refine Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
      | Continue _ =>
        apply Bounded.ite_same
        · intro _; exact Bounded.pure_le _ _
        · intro _
          refine Bounded.bind_lift fun _ _ => ?_
          apply Bounded.ite_same
          · intro _; exact Bounded.pure_le _ _
          · intro _
            refine Bounded.bind_lift fun _ _ => ?_
            refine Bounded.bind_lift fun p1 hp1 => ?_
            rcases p1 with ⟨s, index_mut_back⟩; dsimp only
            have hback0 : ∀ x, (index_mut_back x).length = out.length :=
              (Counted.len_index_mut_range_to hp1).2.2
            refine Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.write.work _ s)
              (fun p2 _ _ => ?_) (by omega)
            rcases p2 with ⟨_, s1⟩; dsimp only
            refine Bounded.bind_lift fun cf2 _ => ?_
            cases cf2 with
            | Break _ => refine Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
            | Continue _ =>
              refine Bounded.bind_lift fun p3 hp3 => ?_
              rcases p3 with ⟨s2, index_mut_back1⟩; dsimp only
              have hs2_le : s2.length ≤ out.length := by
                have := Counted.len_le_index_mut_range hp3
                rw [hback0 s1] at this; exact this
              have hback1 : ∀ x, (index_mut_back1 x).length = out.length := fun x => by
                rw [(Counted.len_index_mut_range hp3).2.2 x, hback0 s1]
              refine Bounded.bind_sub
                (Bounded.copy_from_slice_le core.marker.CopyU8 s2 data hs2_le)
                (fun s3 _ _ => ?_) (by omega)
              refine Bounded.bind_lift fun p4 hp4 => ?_
              rcases p4 with ⟨s4, _⟩; dsimp only
              have hs4_le : s4.length ≤ out.length := by
                have := Counted.len_le_index_mut_range_to hp4
                rw [hback1 s3] at this; exact this
              refine Bounded.bind_sub
                ((icmp_seal6_div3 src dst s4).mono (by omega : s4.length / 3 + 170 ≤ out.length / 3 + 170))
                (fun p5 _ _ => ?_) (by omega)
              rcases p5 with ⟨_, _⟩; dsimp only
              exact Bounded.pure_le _ _

private theorem get_mut_range_to_len {s val : Slice U8} {back : Option (Slice U8) → Slice U8}
    {r : core.ops.range.RangeTo Usize}
    (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s r =
      ok (some val, back)) :
    val.length ≤ s.length := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.1]
    simp [Slice.length]
  · simp only [ok.injEq, Prod.mk.injEq] at h
    cases h.1

private theorem get_mut_range_to_back_len {s : Slice U8} {o : Option (Slice U8)}
    {back : Option (Slice U8) → Slice U8} {r : core.ops.range.RangeTo Usize}
    (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s r =
      ok (o, back)) (o' : Option (Slice U8)) :
    (back o').length = s.length := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    cases o' with
    | none => rfl
    | some x => dsimp only; split <;> simp [Slice.length, List.length_setSlice!]
  · simp only [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]

private theorem emit_room_len {s r : Slice U8} {back : Slice U8 → Slice U8}
    {n : Usize} {c : Nat}
    (h : (fictionet_codec.Counted.emit.room s n).run = ok ((r, back), c)) :
    r.length ≤ s.length := by
  have he := (fictionet_codec.Counted.emit.room.erase s n (r, back)).2 ⟨c, h⟩
  have hu : (core.cmp.impls.OrdUsize.min n (Slice.len s)).val ≤ s.length := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  simp only [fictionet_codec.emit.room, Std.lift, bind_ok, core.slice.Slice.split_at_mut,
    hu, ↓reduceDIte, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
  rw [← he.1]
  simp [Slice.length, List.splitAt_eq, List.length_drop]

theorem put_bytes_emit_work (pb : fictionet_codec.emit.PutBytes) (out : Slice U8) :
    Bounded (fictionet_codec.Counted.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb out)
      (10 + out.length) := by
  have hgm : ∀ (s val : Slice U8) (back : Option (Slice U8) → Slice U8)
      (r : core.ops.range.RangeTo Usize),
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s r =
        ok (some val, back) →
      val.length ≤ s.length :=
    fun _ _ _ _ h => get_mut_range_to_len h
  unfold fictionet_codec.Counted.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit
  bound_done_split

theorem ndp_put_message_emit_work (pm : fictionet_proto_link.ndp.PutMessage) (out : Slice U8) :
    Bounded (fictionet_proto_link.Counted.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit pm out)
      (fictionet_codec.Counted.emit.room.cost + 20 + 2 * out.length) := by
  unfold fictionet_proto_link.Counted.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit
  refine (Bounded.bind_tick (K := fictionet_codec.Counted.emit.room.cost + 19 + 2 * out.length) ?_).mono (by omega)
  apply Bounded.bind_lift; intro i _
  apply Bounded.bind_lift; intro count _
  apply Bounded.bind_lift; intro endPos _
  apply Bounded.bind_lift; intro s _
  apply Bounded.bind_lift; intro o _
  apply Bounded.bind_lift; intro pair hgm
  rcases pair with ⟨o1, get_mut_back⟩
  apply Bounded.mono (K := (1 + out.length) + (fictionet_codec.Counted.emit.room.cost + 10 + out.length))
  · refine Bounded.bind_dep (K₁ := 1 + out.length)
      (K₂ := fictionet_codec.Counted.emit.room.cost + 10 + out.length) ?_ ?_
    · cases o with
      | none => exact Bounded.pure_le _ _
      | some fromS =>
        cases o1 with
        | none => exact Bounded.pure_le _ _
        | some toS =>
          have hle := get_mut_range_to_len hgm
          refine (Bounded.bind (Bounded.copy_from_slice_le core.marker.CopyU8 toS fromS hle)
            fun _ => Bounded.pure _).mono (by omega)
    · intro out1 c1 hr1
      have hout1_len : out1.length = out.length := by
        cases o with
        | none =>
          rw [(Counted.run_pure_value_ok hr1).1]
          exact get_mut_range_to_back_len hgm o1
        | some fromS =>
          cases o1 with
          | none =>
            rw [(Counted.run_pure_value_ok hr1).1]
            exact get_mut_range_to_back_len hgm none
          | some toS =>
            obtain ⟨to1, _, _, _, hr2, _⟩ := Counted.run_bind_inv_explicit hr1
            rw [(Counted.run_pure_value_ok hr2).1]
            exact get_mut_range_to_back_len hgm (some to1)
      split
      · exact Bounded.pure_le _ _
      · apply Bounded.mono (K := fictionet_codec.Counted.emit.room.cost + (10 + out.length))
        · refine Bounded.bind_dep (fictionet_codec.Counted.emit.room.bounded out1 count)
            fun p cr hroom => ?_
          rcases p with ⟨s1, room_back⟩
          have hs1_le : s1.length ≤ out.length := by
            have := emit_room_len hroom
            omega
          have hpb : Bounded (fictionet_codec.Counted.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pm.options s1)
              (10 + out.length) := (put_bytes_emit_work pm.options s1).mono (by omega)
          apply Bounded.mono (K := (10 + out.length) + 0)
          · exact Bounded.bind hpb fun _ => Bounded.bind_lift fun _ _ => Bounded.pure _
          · omega
        · omega
  · omega

end RouterProofs.Work.Message
