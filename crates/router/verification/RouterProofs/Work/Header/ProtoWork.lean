import CoreProofs.Lemmas.CountedBound
import CodecWork.Blocks
import IpWork.ProtocolHelpers
import IpWork.ProtocolV4
import IpWork.ChecksumV6
import FictionetCodecCounted.checksum_Run
import FictionetCodecCounted.checksum_Internet_take
import FictionetCodecCounted.checksum_Internet_take_long
import FictionetCodecCounted.checksum_Internet_Insts_Fictionet_codecParseBytewise_run
import FictionetProtoIpCounted.ipv4_options_checked
import FictionetProtoIpCounted.ipv4_options_ok
import FictionetProtoIpCounted.ipv4_decode_other
import FictionetProtoIpCounted.ipv4_decode
import FictionetProtoIpCounted.ipv6_find_jumbo_loop
import FictionetProtoIpCounted.ipv6_jumbo_field
import FictionetProtoIpCounted.ipv6_payload_length
import FictionetProtoIpCounted.ipv6_inspect_length
import FictionetProtoIpCounted.ipv6_walk_to_upper_loop
import FictionetProtoIpCounted.ipv6_upper_skipping_ah
import FictionetProtoIpCounted.ipv6_carries_icmp6_error_or_redirect
import FictionetProtoIpCounted.icmp_checksum6
import FictionetProtoIpCounted.icmp_read_v4
import FictionetProtoIpCounted.icmp_read_v6
import RouterProofs.Work.Options

/-! # Work bounds for IP/ICMP protocol readers called by `header` -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.Header

theorem checksum_internet_tight (bytes : Slice U8) :
    Bounded (fictionet_codec.Counted.checksum.internet bytes) (bytes.length + 130) := by
  unfold fictionet_codec.Counted.checksum.internet
  bound_done_split

theorem checksum_internet_take_tight (self : fictionet_codec.checksum.Internet)
    (bytes : Slice U8) (how : fictionet_codec.checksum.Run) :
    Bounded (fictionet_codec.Counted.checksum.Internet.take self bytes how)
      (bytes.length + 130) := by
  have htot : ∀ rest : Slice U8,
      Bounded (fictionet_codec.Counted.checksum.total_le rest how) (rest.length + 115) := by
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
      (bytes.length + 115 +
        (fictionet_codec.Counted.checksum.fold_to_16.cost +
          (fictionet_codec.Counted.checksum.swapped.cost +
            (fictionet_codec.Counted.checksum.add.cost +
              fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost)))))
    ?_).mono (by omega)
  refine Bounded.bind
    (K₁ := fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte.cost)
    (K₂ := bytes.length + 115 +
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
  · rintro ⟨self1, at_⟩
    refine Bounded.bind_lift fun rest hrest => ?_
    have hrest_le : rest.length ≤ bytes.length := by
      have := Counted.len_index_range_from hrest; omega
    refine Bounded.bind ((htot rest).mono (by omega : rest.length + 115 ≤ bytes.length + 115))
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

theorem checksum_internet_run_tight (self : fictionet_codec.checksum.Internet)
    (bytes : Slice U8) :
    Bounded (fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
      self bytes) (bytes.length + 135) := by
  unfold fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
    fictionet_codec.Counted.checksum.Internet.take_long
  refine (Bounded.bind_tick (K := bytes.length + 134) ?_).mono (by omega)
  apply Bounded.ite_same
  · intro _; exact (checksum_internet_take_tight self bytes .Short).mono (by omega)
  · intro _
    exact (Bounded.bind_tick (checksum_internet_take_tight self bytes .Blocks)).mono (by omega)

theorem icmp_checksum6_tight (src dst : U128) (bytes : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.checksum6 src dst bytes)
      (bytes.length + 150) := by
  have hconst :
      1 + (fictionet_proto_ip.Counted.icmp.pseudo6.cost +
        (135 + fictionet_codec.Counted.checksum.Internet.value.cost)) ≤ 150 := by decide
  unfold fictionet_proto_ip.Counted.icmp.checksum6
  refine (Bounded.bind_tick
    (K := fictionet_proto_ip.Counted.icmp.pseudo6.cost +
      ((bytes.length + 135) + fictionet_codec.Counted.checksum.Internet.value.cost))
    ?_).mono (by omega)
  refine Bounded.bind_lift fun i1 _ => ?_
  refine Bounded.bind (fictionet_proto_ip.Counted.icmp.pseudo6.bounded src dst i1) fun sum => ?_
  refine Bounded.bind (checksum_internet_run_tight sum bytes) fun ⟨_, sum1⟩ => ?_
  exact fictionet_codec.Counted.checksum.Internet.value.bounded sum1

private theorem ipv6_find_jumbo_loop_tight (p : Slice U8) (stop j : Usize) :
    Bounded (fictionet_proto_ip.Counted.ipv6.find_jumbo_loop p stop j)
      ((stop.val - j.val) + 12) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [fictionet_proto_ip.Counted.ipv6.find_jumbo_loop]
    apply Bounded.ite_same
    · intro hlt
      have hjlt : j.val < stop.val := by scalar_tac
      refine (Bounded.bind_tick (K := (stop.val - j.val) + 11) ?_).mono (by omega)
      refine Bounded.bind_lift fun kind _ => ?_
      apply Bounded.ite_same
      · intro _
        refine Bounded.bind_lift fun at1 hat1 => ?_
        have hat1v := Library.add_val hat1
        have h1 : (1#usize).val = 1 := rfl
        exact (ih (stop.val - at1.val) (by omega) at1 rfl).mono (by omega)
      · intro _
        refine Bounded.bind_lift fun i _ => ?_
        apply Bounded.ite_same
        · intro _; exact Bounded.pure_le _ _
        · intro _
          refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.bind_lift fun data _ => Bounded.bind_lift fun _ _ => ?_
          apply Bounded.ite_same
          · intro _; exact Bounded.pure_le _ _
          · intro _
            apply Bounded.ite_same
            · intro _
              apply Bounded.ite_same
              · intro _
                refine Bounded.bind_lift fun i4 _ => ?_
                unfold fictionet_proto_ip.Counted.ipv6.jumbo_value
                refine (Bounded.bind (K₂ := 0)
                  (Bounded.bind_tick
                    (fictionet_proto_ip.Counted.ipv6.jumbo_value_loop_rounds_le p i4 stop 0#u32 0#usize))
                  fun _ => Bounded.pure _).mono ?_
                have h0 : (0#usize).val = 0 := rfl
                omega
              · intro _; exact Bounded.pure_le _ _
            · intro _
              refine Bounded.bind_liftT fun i4 hi4 => Bounded.bind_lift fun at1 hat1 => ?_
              have hi4v := Library.add_val hi4
              have hat1v := Library.add_val hat1
              have h2 : (2#usize).val = 2 := rfl
              exact (ih (stop.val - at1.val) (by omega) at1 rfl).mono (by omega)
    · intro _; exact Bounded.pure_le _ _

theorem ipv6_inspect_length_work (p : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.ipv6.inspect_length p) (p.length + 30) := by
  have hjf : Bounded (fictionet_proto_ip.Counted.ipv6.jumbo_field p) (p.length + 16) := by
    unfold fictionet_proto_ip.Counted.ipv6.jumbo_field
    refine (Bounded.bind_tick (K := p.length + 15) ?_).mono (by omega)
    refine Bounded.bind_lift fun _ _ => ?_
    apply Bounded.ite_same
    · intro _; exact Bounded.pure_le _ _
    · intro _
      refine Bounded.bind_lift fun _ _ => ?_
      apply Bounded.ite_same
      · intro _; exact Bounded.pure_le _ _
      · intro _
        refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
          Bounded.bind_lift fun _ _ => Bounded.bind_liftT fun _ _ =>
          Bounded.bind_lift fun end_ _ => ?_
        apply Bounded.ite_same
        · intro _; exact Bounded.pure_le _ _
        · intro hnot
          have hend_le : end_.val ≤ p.length := by
            have : ¬ p.len < end_ := hnot
            scalar_tac
          refine Bounded.bind_lift fun i8 _ => ?_
          unfold fictionet_proto_ip.Counted.ipv6.find_jumbo
          exact (Bounded.bind_tick (ipv6_find_jumbo_loop_tight p end_ i8)).mono (by omega)
  have hpl : ∀ base, Bounded (fictionet_proto_ip.Counted.ipv6.payload_length p base)
      (p.length + 20) := by
    intro base
    unfold fictionet_proto_ip.Counted.ipv6.payload_length
    refine (Bounded.bind_tick (K := p.length + 19) ?_).mono (by omega)
    apply Bounded.ite_same
    · intro _; exact Bounded.pure_le _ _
    · intro _
      refine (Bounded.bind (K₂ := 0) hjf fun o => ?_).mono (by omega)
      cases o with
      | none => exact Bounded.pure _
      | some _ =>
        exact Bounded.bind_lift fun _ _ =>
          Bounded.ite_same (fun _ => Bounded.pure _) (fun _ => Bounded.pure _)
  have hbe16 : 1 + fictionet_proto_ip.Counted.ipv6.be16.cost + 20 ≤ 30 := by decide
  unfold fictionet_proto_ip.Counted.ipv6.inspect_length
  refine (Bounded.bind_tick
    (K := fictionet_proto_ip.Counted.ipv6.be16.cost + ((p.length + 20) + 0))
    ?_).mono (by omega)
  refine Bounded.bind (fictionet_proto_ip.Counted.ipv6.be16.bounded p 4#usize) fun _ => ?_
  refine Bounded.bind_lift fun base _ => ?_
  refine Bounded.bind (K₂ := 0) (hpl base) fun _ => ?_
  refine Bounded.bind_lift fun _ _ => ?_
  apply Bounded.ite_same
  · intro _; exact Bounded.pure _
  · intro _
    refine Bounded.bind_lift fun _ _ => ?_
    apply Bounded.ite_same
    · intro _; exact Bounded.pure _
    · intro _; exact Bounded.liftT _

private theorem extension_size_ge_8 (next len : U8) (sz : Usize) (c : Nat)
    (h : (fictionet_proto_ip.Counted.ipv6.extension_size next len).run = ok (sz, c)) :
    8 ≤ sz.val := by
  have he := (fictionet_proto_ip.Counted.ipv6.extension_size.erase next len sz).2 ⟨c, h⟩
  unfold fictionet_proto_ip.ipv6.extension_size at he
  split at he
  · simp only [ok.injEq] at he; subst he; decide
  · split at he
    · simp only [Std.lift, bind_ok] at he
      obtain ⟨i1, hi1, he⟩ := Library.bind_ok_inv he
      have h1 := Library.add_val hi1
      have h2 := Library.mul_val he
      scalar_tac
    · simp only [Std.lift, bind_ok] at he
      obtain ⟨i1, hi1, he⟩ := Library.bind_ok_inv he
      have h2 := Library.add_val he
      scalar_tac

private theorem ipv6_walk_to_upper_loop_tight (p : Slice U8) (odd : fictionet_proto_ip.ipv6.OddAh)
    (next : U8) (j : Usize) :
    Bounded (fictionet_proto_ip.Counted.ipv6.walk_to_upper_loop p odd next j)
      ((p.length - j.val) + 10) := by
  have hstep :
      1 + (fictionet_proto_ip.Counted.ipv6.chained.cost +
        (fictionet_proto_ip.Counted.ipv6.fragment_offset.cost +
          (fictionet_proto_ip.Counted.ipv6.extension_size.cost +
            fictionet_proto_ip.Counted.ipv6.ah_misaligned.cost))) ≤ 8 := by decide
  generalize hk : p.length - j.val = k
  induction k using Nat.strong_induction_on generalizing next j with
  | _ k ih =>
    subst hk
    rw [fictionet_proto_ip.Counted.ipv6.walk_to_upper_loop.eq_def]
    apply Bounded.ite_same
    · intro _; exact Bounded.pure_le _ _
    · intro _
      refine (Bounded.bind_tick
        (K := (p.length - j.val) + 9) ?_).mono (by omega)
      refine (Bounded.bind
        (K₂ := (p.length - j.val) + 9 - fictionet_proto_ip.Counted.ipv6.chained.cost)
        (fictionet_proto_ip.Counted.ipv6.chained.bounded next) fun b => ?_).mono (by omega)
      apply Bounded.ite_same
      · intro _
        refine Bounded.bind_lift fun rest hrest => ?_
        have hrestv : rest.val = p.length - j.val := by
          have : rest = core.num.Usize.saturating_sub p.len j := by simpa [Std.lift] using hrest.symm
          rw [this, Library.usize_saturating_sub_val, Slice.len_val]
        apply Bounded.ite_same
        · intro _; exact Bounded.pure_le _ _
        · intro _
          refine (Bounded.bind
            (K₂ := (p.length - j.val) + 9 - fictionet_proto_ip.Counted.ipv6.chained.cost -
              fictionet_proto_ip.Counted.ipv6.fragment_offset.cost)
            (fictionet_proto_ip.Counted.ipv6.fragment_offset.bounded p j) fun _ => ?_).mono (by omega)
          apply Bounded.ite_same
          · intro _; exact Bounded.pure_le _ _
          · intro _
            refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun i3 _ => ?_
            refine (Bounded.bind_dep
              (K₂ := (p.length - j.val) + 9 - fictionet_proto_ip.Counted.ipv6.chained.cost -
                fictionet_proto_ip.Counted.ipv6.fragment_offset.cost -
                fictionet_proto_ip.Counted.ipv6.extension_size.cost)
              (fictionet_proto_ip.Counted.ipv6.extension_size.bounded next i3)
              fun size cs hs => ?_).mono (by omega)
            have hsz8 := extension_size_ge_8 next i3 size cs hs
            refine (Bounded.bind
              (K₂ := (p.length - j.val) + 9 - fictionet_proto_ip.Counted.ipv6.chained.cost -
                fictionet_proto_ip.Counted.ipv6.fragment_offset.cost -
                fictionet_proto_ip.Counted.ipv6.extension_size.cost -
                fictionet_proto_ip.Counted.ipv6.ah_misaligned.cost)
              (fictionet_proto_ip.Counted.ipv6.ah_misaligned.bounded next size) fun _ => ?_).mono (by omega)
            refine (Bounded.bind (K₁ := 0)
              (K₂ := (p.length - j.val) + 9 - fictionet_proto_ip.Counted.ipv6.chained.cost -
                fictionet_proto_ip.Counted.ipv6.fragment_offset.cost -
                fictionet_proto_ip.Counted.ipv6.extension_size.cost -
                fictionet_proto_ip.Counted.ipv6.ah_misaligned.cost)
              (by cases odd <;> exact Bounded.pure _) fun _ => ?_).mono (by omega)
            apply Bounded.ite_same
            · intro _; exact Bounded.pure_le _ _
            · intro _
              apply Bounded.ite_same
              · intro _; exact Bounded.pure_le _ _
              · intro hnot_gt
                have hsz_le : size.val ≤ p.length - j.val := by
                  have : ¬ size > rest := hnot_gt
                  rw [← hrestv]; scalar_tac
                refine Bounded.bind_lift fun next1 hn1 => Bounded.bind_lift fun at1 hat1 => ?_
                have hjlt : j.val < p.length := by
                  have := Counted.slice_index_lt p j next1 hn1; scalar_tac
                have hat1v := Library.add_val hat1
                exact (ih (p.length - at1.val) (by omega) next1 at1 rfl).mono (by omega)
      · intro _; exact Bounded.pure_le _ _

theorem ipv6_carries_icmp6_error_or_redirect_work (p : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.ipv6.carries_icmp6_error_or_redirect p)
      (2 * p.length + 50) := by
  have hu : ∀ (s : Slice U8) (next : U8) (start : Usize),
      Bounded (fictionet_proto_ip.Counted.ipv6.upper_skipping_ah s next start)
        (s.length + 14) := by
    intro s next start
    unfold fictionet_proto_ip.Counted.ipv6.upper_skipping_ah
      fictionet_proto_ip.Counted.ipv6.walk_to_upper
    exact (Bounded.bind_tick (Bounded.bind_tick
      (ipv6_walk_to_upper_loop_tight s .Skipped next start))).mono (by omega)
  unfold fictionet_proto_ip.Counted.ipv6.carries_icmp6_error_or_redirect
  refine (Bounded.bind_tick (K := 2 * p.length + 49) ?_).mono (by omega)
  apply Bounded.ite_same
  · intro _; exact Bounded.pure_le _ _
  · intro _
    refine (Bounded.bind (K₂ := p.length + 14) (ipv6_inspect_length_work p) fun _ => ?_).mono (by omega)
    refine Bounded.bind_lift fun s hs => Bounded.bind_lift fun i1 _ => ?_
    have hsle : s.length ≤ p.length := by
      have ⟨h1, h2⟩ := Counted.len_index_range_to hs; omega
    refine (Bounded.bind (K₂ := 0)
      ((hu s i1 fictionet_proto_ip.ipv6.HEADER).mono (by omega : s.length + 14 ≤ p.length + 14))
      fun o => ?_).mono (by omega)
    cases o with
    | none => exact Bounded.pure _
    | some _ =>
      apply Bounded.ite_same
      · intro _; exact Bounded.pure _
      · intro _
        apply Bounded.ite_same
        · intro _; exact Bounded.pure _
        · intro _; exact Bounded.bind_lift fun _ _ => Bounded.pure _

theorem icmp_read_v4_work (bytes : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.read_v4 bytes)
      (fictionet_proto_ip.Counted.icmp.read.cost + 140 + bytes.length) := by
  unfold fictionet_proto_ip.Counted.icmp.read_v4
  refine (Bounded.bind_tick
    (K := fictionet_proto_ip.Counted.icmp.read.cost + (bytes.length + 130)) ?_).mono (by omega)
  refine Bounded.bind (K₂ := bytes.length + 130)
    (fictionet_proto_ip.Counted.icmp.read.bounded .V4 bytes) fun r => ?_
  cases r with
  | Err _ => exact Bounded.pure_le _ _
  | Ok _ =>
    exact (Bounded.bind (K₂ := 0) (checksum_internet_tight bytes) fun _ =>
      Bounded.ite_same (fun _ => Bounded.pure _) (fun _ => Bounded.pure _)).mono (by omega)

theorem icmp_read_v6_work (src dst : U128) (bytes : Slice U8) :
    Bounded (fictionet_proto_ip.Counted.icmp.read_v6 src dst bytes)
      (fictionet_proto_ip.Counted.icmp.read.cost + 160 + bytes.length) := by
  unfold fictionet_proto_ip.Counted.icmp.read_v6
  refine (Bounded.bind_tick
    (K := fictionet_proto_ip.Counted.icmp.read.cost + (bytes.length + 150)) ?_).mono (by omega)
  refine Bounded.bind (K₂ := bytes.length + 150)
    (fictionet_proto_ip.Counted.icmp.read.bounded .V6 bytes) fun r => ?_
  cases r with
  | Err _ => exact Bounded.pure_le _ _
  | Ok _ =>
    exact (Bounded.bind (K₂ := 0) (icmp_checksum6_tight src dst bytes) fun _ =>
      Bounded.ite_same (fun _ => Bounded.pure _) (fun _ => Bounded.pure _)).mono (by omega)

private theorem array_range_to_bound_60 (a : Array U8 60#usize)
    (r : core.ops.range.RangeTo Usize) (s : Slice U8) (back : Slice U8 → Array U8 60#usize)
    (h : core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
      a r = ok (s, back)) : r.end.val ≤ 60 ∧ s.length ≤ 60 := by
  unfold core.array.Array.index_mut at h
  obtain ⟨⟨x, k⟩, hp, heq⟩ := Counted.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at heq
  have hs : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) a.to_slice r = ok (x, k) := hp
  have h60 : r.end.val ≤ 60 := by simpa using (Counted.len_index_mut_range_to' hs).2
  have hs60 : s.length ≤ 60 := by
    rw [← heq.1]
    have := (Counted.len_index_mut_range_to' hs).1
    simpa using this.le.trans h60
  exact ⟨h60, hs60⟩

theorem ipv4_decode_tight (p : Slice U8) (direction : fictionet_proto_ip.ip.Direction) :
    Bounded (fictionet_proto_ip.Counted.ipv4.decode p direction) 580 := by
  have hchk : ∀ header_len,
      Bounded (fictionet_proto_ip.Counted.ipv4.options_checked p header_len direction) 360 := by
    intro header_len
    unfold fictionet_proto_ip.Counted.ipv4.options_checked
    refine (Bounded.bind_tick (K := 359) ?_).mono (by omega)
    refine Bounded.bind_lift fun ⟨s, back⟩ harr => ?_
    obtain ⟨hhl60, hs60⟩ := array_range_to_bound_60 _ _ s back harr
    dsimp only at hhl60
    clear harr
    refine Bounded.bind_lift fun s1 _ => ?_
    refine (Bounded.bind (K₂ := 288)
      (Bounded.copy_from_slice_le core.marker.CopyU8 s s1 hs60) fun s2 => ?_).mono (by omega)
    refine (Bounded.bind (K₂ := 0)
      ((RouterProofs.Work.Options.check_v4_option_contents_tight (back s2) header_len direction).mono
        (by omega : (header_len.val - 20) * 7 + 8 ≤ 288)) fun r => ?_).mono (by omega)
    cases r <;> exact Bounded.pure _
  have hok : ∀ header_len,
      Bounded (fictionet_proto_ip.Counted.ipv4.options_ok p header_len direction) 362 := by
    intro header_len
    unfold fictionet_proto_ip.Counted.ipv4.options_ok
    refine (Bounded.bind_tick (K := 361) ?_).mono (by omega)
    apply Bounded.ite_same
    · intro _; exact Bounded.pure_le _ _
    · intro _; exact (hchk header_len).mono (by omega)
  have hother : ∀ first : U8,
      Bounded (fictionet_proto_ip.Counted.ipv4.decode_other p first direction) 565 := by
    intro first
    have hconst :
        1 + (190 + (fictionet_proto_ip.Counted.ipv4.be16.cost +
          (362 + fictionet_proto_ip.Counted.ipv4.fields.cost))) ≤ 565 := by decide
    unfold fictionet_proto_ip.Counted.ipv4.decode_other
    refine (Bounded.bind_tick
      (K := 190 + (fictionet_proto_ip.Counted.ipv4.be16.cost +
        (362 + fictionet_proto_ip.Counted.ipv4.fields.cost))) ?_).mono (by omega)
    refine Bounded.bind_lift fun _ _ => ?_
    apply Bounded.ite_same
    · intro _; exact Bounded.pure_le _ _
    · intro _
      refine Bounded.bind_lift fun i1 h1 => Bounded.bind_lift fun i2 h2 =>
        Bounded.bind_lift fun hl h3 => ?_
      have hhl60 : hl.val ≤ 60 := by
        have hi1 : i1.val ≤ 15 := by
          have : i1 = first &&& 15#u8 := by simpa [Std.lift] using h1.symm
          rw [this, UScalar.val_and]; exact Nat.and_le_right
        have hi2 : i2.val = i1.val := by
          have : i2 = UScalar.cast .Usize i1 := by simpa [Std.lift] using h2.symm
          rw [this, U8.cast_Usize_val_eq]
        have hm := Library.mul_val h3; scalar_tac
      apply Bounded.ite_same
      · intro _; exact Bounded.pure_le _ _
      · intro _
        apply Bounded.ite_same
        · intro _; exact Bounded.pure_le _ _
        · intro _
          refine Bounded.bind_lift fun s hs => ?_
          have hs60 : s.length ≤ 60 := by
            have := (Counted.len_index_range_to hs).1; dsimp only at this; omega
          refine Bounded.bind
            ((checksum_internet_tight s).mono (by omega : s.length + 130 ≤ 190)) fun _ => ?_
          apply Bounded.ite_same
          · intro _; exact Bounded.pure_le _ _
          · intro _
            refine Bounded.bind (fictionet_proto_ip.Counted.ipv4.be16.bounded p 2#usize) fun _ => ?_
            refine Bounded.bind_lift fun tl _ => ?_
            apply Bounded.ite_same
            · intro _; exact Bounded.pure_le _ _
            · intro _
              apply Bounded.ite_same
              · intro _; exact Bounded.pure_le _ _
              · intro _
                refine Bounded.bind (hok hl) fun _ => ?_
                apply Bounded.ite_same
                · intro _
                  exact (Bounded.bind (K₂ := 0)
                    (fictionet_proto_ip.Counted.ipv4.fields.bounded p hl tl)
                    fun _ => Bounded.pure _).mono (by omega)
                · intro _; exact Bounded.pure_le _ _
  have hdec_const :
      1 + (fictionet_proto_ip.Counted.ipv4.be32.cost + 565) ≤ 580 ∧
      fictionet_proto_ip.Counted.ipv4.be32.cost +
        (fictionet_proto_ip.Counted.ipv4.be32.cost +
          (fictionet_proto_ip.Counted.ipv4.be32.cost +
            (fictionet_proto_ip.Counted.ipv4.be32.cost +
              (fictionet_codec.Counted.checksum.Internet.of_total.cost +
                fictionet_codec.Counted.checksum.Internet.value.cost)))) ≤ 565 := by decide
  unfold fictionet_proto_ip.Counted.ipv4.decode
  refine (Bounded.bind_tick (K := fictionet_proto_ip.Counted.ipv4.be32.cost + 565) ?_).mono (by omega)
  apply Bounded.ite_same
  · intro _; exact Bounded.pure_le _ _
  · intro _
    refine Bounded.bind (fictionet_proto_ip.Counted.ipv4.be32.bounded p 0#usize) fun _ => ?_
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun first _ => ?_
    apply Bounded.ite_same
    · intro _; exact hother first
    · intro _
      refine (Bounded.bind (fictionet_proto_ip.Counted.ipv4.be32.bounded p 4#usize) fun _ =>
        Bounded.bind (fictionet_proto_ip.Counted.ipv4.be32.bounded p 8#usize) fun _ =>
        Bounded.bind (fictionet_proto_ip.Counted.ipv4.be32.bounded p 12#usize) fun _ =>
        Bounded.bind (fictionet_proto_ip.Counted.ipv4.be32.bounded p 16#usize) fun _ =>
        Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
        Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
        Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun sum _ =>
        Bounded.bind (fictionet_codec.Counted.checksum.Internet.of_total.bounded sum) fun i10 =>
        Bounded.bind (K₂ := 0) (fictionet_codec.Counted.checksum.Internet.value.bounded i10) fun _ =>
          Bounded.ite_same (fun _ => Bounded.pure _) (fun _ =>
            Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.ite_same (fun _ => Bounded.pure _) (fun _ =>
              Bounded.ite_same (fun _ => Bounded.pure _) (fun _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.pure _)))).mono (by omega)

end RouterProofs.Work.Header
