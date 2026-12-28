import CoreProofs.Lemmas.CountedBound
import IpWork.FixedWrites
import IpWork.FixedMessageWork
import IpWork.QueueFrontCalls
import Ipv4Write
import Ipv6Write
import Library
import FictionetRouterCounted.options_quad
import FictionetRouterCounted.message_message4
import FictionetRouterCounted.message_message6
import FictionetRouterCounted.message_outgoing
import FictionetRouterCounted.message_quoted
import FictionetRouterCounted.message_written
import FictionetRouterCounted.message_write4
import FictionetRouterCounted.message_HOPS
import FictionetRouterCounted.message_REDIRECT
import FictionetRouterCounted.message_LONGEST4
import FictionetRouterCounted.message_answer_echo
import RouterProofs.Effect.Common
import RouterProofs.Work.Message.ProtoWork
import RouterProofs.Work.Message.NdpWork

/-! # Work bounds for ICMP error, redirect, and echo reply writers

Counted step bounds for all non-constant-cost functions in `router/src/message.rs`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work.Message

theorem write4_work (octets : Slice U8) (report : message.Report)
    (ends : U32 × U32) (identification : U16) (out : Slice U8) :
    Bounded (fictionet_router.Counted.message.write4 octets report ends identification out)
      (fictionet_router.Counted.message.message4.cost +
       fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
       fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
       fictionet_proto_ip.Counted.icmp.check_next_hop_mtu.cost +
       fictionet_proto_ip.Counted.icmp.sent_length.cost +
       fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
       fictionet_proto_ip.Counted.icmp.be16.cost + 550 + out.length + out.length / 3) := by
  rcases ends with ⟨_, _⟩
  unfold fictionet_router.Counted.message.write4
  dsimp only
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun quote _ => ?_
  refine Bounded.bind_lift fun p0 hp0 => ?_
  rcases p0 with ⟨body, _⟩; dsimp only
  have hbody_le : body.length ≤ out.length := Counted.len_le_index_mut_range_from hp0
  refine Bounded.bind_sub (fictionet_router.Counted.message.message4.bounded report)
    (fun m _ _ => ?_) (by omega)
  refine Bounded.bind_sub
    ((icmp_encode_v4_work m quote body).mono (by omega :
      fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
      fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
      fictionet_proto_ip.Counted.icmp.check_next_hop_mtu.cost +
      fictionet_proto_ip.Counted.icmp.sent_length.cost +
      fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
      fictionet_proto_ip.Counted.icmp.be16.cost + 420 + body.length + body.length / 3 ≤
      fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
      fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
      fictionet_proto_ip.Counted.icmp.check_next_hop_mtu.cost +
      fictionet_proto_ip.Counted.icmp.sent_length.cost +
      fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
      fictionet_proto_ip.Counted.icmp.be16.cost + 420 + out.length + out.length / 3))
    (fun p1 _ _ => ?_) (by omega)
  rcases p1 with ⟨r, _⟩; dsimp only
  cases r with
  | Err _ => exact Bounded.pure_le _ _
  | Ok _ =>
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    exact (fictionet_proto_ip.Counted.ipv4.write.work _ _).mono (by omega)

theorem write6_work (octets : Slice U8) (report : message.Report)
    (src dst : U128) (out : Slice U8) :
    Bounded (fictionet_router.Counted.message.write6 octets report src dst out)
      (fictionet_router.Counted.message.message6.cost +
       fictionet_router.Counted.message.outgoing.cost +
       fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
       fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
       fictionet_proto_ip.Counted.icmp.sent_length.cost + 400 + out.length + out.length / 3) := by
  unfold fictionet_router.Counted.message.write6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun quote _ => ?_
  refine Bounded.bind_lift fun p0 hp0 => ?_
  rcases p0 with ⟨body, _⟩; dsimp only
  have hbody_le : body.length ≤ out.length := Counted.len_le_index_mut_range_from hp0
  refine Bounded.bind_sub (fictionet_router.Counted.message.message6.bounded report)
    (fun m _ _ => ?_) (by omega)
  refine Bounded.bind_sub
    ((icmp_encode_v6_work src dst m quote body).mono (by omega :
      fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
      fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
      fictionet_proto_ip.Counted.icmp.sent_length.cost + 300 + body.length + body.length / 3 ≤
      fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
      fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
      fictionet_proto_ip.Counted.icmp.sent_length.cost + 300 + out.length + out.length / 3))
    (fun p1 _ _ => ?_) (by omega)
  rcases p1 with ⟨r, _⟩; dsimp only
  cases r with
  | Err _ => exact Bounded.pure_le _ _
  | Ok _ =>
    refine Bounded.bind_sub (fictionet_router.Counted.message.outgoing.bounded src dst message.HOPS)
      (fun o _ _ => ?_) (by omega)
    exact (fictionet_proto_ip.Counted.ipv6.write.work _ o).mono (by omega)

theorem write_redirect_work (octets : Slice U8) (better : message.Neighbor)
    (src dst : U128) (out : Slice U8) :
    Bounded (fictionet_router.Counted.message.write_redirect octets better src dst out)
      (400 + 3 * out.length +
       fictionet_router.Counted.message.outgoing.cost +
       fictionet_codec.Counted.emit.room.cost +
       ndpPutRedirectBound (min (out.length - 80) 1200)) := by
  have hh : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have hr : (message.REDIRECT : Usize).val = 40 := by unfold message.REDIRECT; rfl
  have hf := fictionet_proto_ip.Counted.ipv6.fixed_uniform octets
  have hnew : ∀ env target d (s3 : Slice U8), s3.length ≤ min (out.length - 80) 1200 →
      Bounded (fictionet_proto_link.Counted.ndp.PutMessage.new env
        (fictionet_proto_link.ndp.Header.Redirect target d) s3)
        (ndpPutRedirectBound (min (out.length - 80) 1200)) := by
    intro env target d s3 hlen
    refine (ndp_put_message_new_redirect_work env target d s3).mono ?_
    unfold ndpPutRedirectBound
    have hmul := Nat.mul_le_mul_right (feedStepCost + viewIterCost) hlen
    omega
  have h6 : ∀ (a : Array U8 6#usize) s,
      (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 6 :=
    fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
  have hidx1200 : ∀ (a : Array U8 1200#usize) (r : core.ops.range.RangeTo Usize) (s : Slice U8),
      core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        a r = ok s → s.length = r.end.val ∧ s.length ≤ 1200 := by
    intro a r s h
    unfold core.array.Array.index at h
    have hs : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) a.to_slice r = ok s := h
    have hlen := Counted.len_index_range_to hs
    have hle := Counted.len_le_index_range_to hs
    exact ⟨hlen.1, by simpa [Array.length_to_slice] using hle⟩
  have hidxm1200 : ∀ (a : Array U8 1200#usize) (r : core.ops.range.Range Usize)
      (s : Slice U8) (back : Slice U8 → Array U8 1200#usize),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        a r = ok (s, back) → s.length ≤ r.end.val ∧ s.length ≤ 1200 := by
    intro a r s back h
    unfold core.array.Array.index_mut at h
    obtain ⟨⟨x, k⟩, hp, heq⟩ := Counted.bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at heq
    rw [← heq.1]
    have hs : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) a.to_slice r = ok (x, k) := hp
    have h1 := (Counted.len_index_mut_range hs).1
    have h2 := Counted.len_le_index_mut_range hs
    exact ⟨by omega, by simpa [Array.length_to_slice] using h2⟩
  unfold fictionet_router.Counted.message.write_redirect
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases better.address with
  | V4 _ => exact Bounded.pure_le _ _
  | V6 _ =>
    refine Bounded.bind_sub hf (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some _ =>
      refine Bounded.bind_lift fun _ _ => ?_
      refine Bounded.bind_lift fun i2 hi2 => ?_
      refine Bounded.bind_lift fun len hlen => ?_
      have hlen_eq : len.val = out.length - 80 := by
        have h1 := Counted.uscalar_sub_ok hi2
        have h2 := Counted.uscalar_sub_ok hlen
        rw [Slice.len_val] at h1
        omega
      refine Bounded.bind_sub (K₁ := 7) ?_ (fun p0 _ _ => ?_) (by omega)
      · cases better.hardware with
        | none => exact Bounded.pure_le _ _
        | some hardware =>
          refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
          refine Bounded.bind_lift fun p _ => ?_
          rcases p with ⟨s, _⟩; dsimp only
          refine Bounded.bind_lift fun s1 hs1 => ?_
          have hs1_len := h6 hardware s1 hs1
          refine (Bounded.bind (K₁ := 7) (K₂ := 0)
            ((Bounded.copy_from_slice core.marker.CopyU8 s s1).mono (K' := 7) (by omega))
            fun _ => Bounded.pure _).mono ?_
          omega
      · rcases p0 with ⟨_, _⟩; dsimp only
        refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
          Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
          Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
          Bounded.bind_lift fun _ _ => ?_
        refine Bounded.bind_lift fun p1 hp1 => ?_
        rcases p1 with ⟨s, _⟩; dsimp only
        have hs_le : s.length ≤ out.length := by
          have h1 := (hidxm1200 _ _ _ _ hp1).1
          dsimp only at h1
          omega
        refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun s1 _ => ?_
        refine Bounded.bind_sub (Bounded.copy_from_slice_le core.marker.CopyU8 s s1 hs_le)
          (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun s3 hs3 => ?_
        have hs3_le : s3.length ≤ min (out.length - 80) 1200 := by
          have h1 := hidx1200 _ _ _ hs3
          dsimp only at h1
          omega
        refine Bounded.bind_sub (hnew _ _ _ s3 hs3_le) (fun r _ _ => ?_) (by omega)
        cases r with
        | Err _ => exact Bounded.pure_le _ _
        | Ok pm =>
          refine Bounded.bind_lift fun p2 hp2 => ?_
          rcases p2 with ⟨s4, _⟩; dsimp only
          have hs4_le : s4.length ≤ out.length := Counted.len_le_index_mut_range_from hp2
          refine Bounded.bind_sub
            ((ndp_put_message_emit_work pm s4).mono (by omega :
              fictionet_codec.Counted.emit.room.cost + 20 + 2 * s4.length ≤
              fictionet_codec.Counted.emit.room.cost + 20 + 2 * out.length))
            (fun _ _ _ => ?_) (by omega)
          refine Bounded.bind_sub
            (fictionet_router.Counted.message.outgoing.bounded src dst fictionet_proto_link.ndp.HOP_LIMIT)
            (fun o1 _ _ => ?_) (by omega)
          exact (fictionet_proto_ip.Counted.ipv6.write.work _ o1).mono (by omega)

/-- Linear upper bound on `message.write` in the quoted packet length. -/
noncomputable def messageWriteBoundOf (octLen : Nat) : Nat :=
  2 * fictionet_router.Counted.message.quoted.cost +
  fictionet_router.Counted.message.written.cost +
  fictionet_router.Counted.message.message4.cost +
  fictionet_router.Counted.message.message6.cost +
  fictionet_router.Counted.message.outgoing.cost +
  fictionet_codec.Counted.emit.room.cost +
  fictionet_proto_ip.Counted.icmp.kind_and_code.cost +
  fictionet_proto_ip.Counted.icmp.check_sent_code.cost +
  fictionet_proto_ip.Counted.icmp.check_next_hop_mtu.cost +
  fictionet_proto_ip.Counted.icmp.sent_length.cost +
  fictionet_proto_ip.Counted.icmp.valid_v4_quote.cost +
  fictionet_proto_ip.Counted.icmp.be16.cost +
  ndpPutRedirectBound (min (octLen + 16) 1200) + 3 * min (octLen + 96) 1280 + 700

/-- Constant upper bound on `message.write` (since the output buffer is `[u8; 1280]`). -/
noncomputable def messageWriteBound : Nat :=
  messageWriteBoundOf 1200

theorem write_work_le (octets : Slice U8) (report : message.Report)
    (ends : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (mtu : Usize) (identification : U16) (out : Array U8 1280#usize) :
    Bounded (fictionet_router.Counted.message.write octets report ends mtu identification out)
      (messageWriteBoundOf octets.length) := by
  have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have herr : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have hred : (message.REDIRECT : Usize).val = 40 := by unfold message.REDIRECT; rfl
  have hopt : (message.OPTION : Usize).val = 8 := by unfold message.OPTION; rfl
  have hl6 : (message.LONGEST6 : Usize).val = 1280 := by unfold message.LONGEST6; rfl
  have hq : ∀ (a b r : Usize) (c : Nat),
      (fictionet_router.Counted.message.quoted a b).run = ok (r, c) →
      r.val ≤ a.val ∧ r.val ≤ b.val := by
    intro a b r c hrun
    have he := (fictionet_router.Counted.message.quoted.erase a b r).2 ⟨c, hrun⟩
    unfold fictionet_router.message.quoted at he
    split at he <;> (simp only [ok.injEq] at he; subst he; constructor <;> scalar_tac)
  have hand : ∀ (x z y : Usize),
      (Std.lift (x &&& z) : Result Usize) = ok y → y.val ≤ x.val := by
    intro x z y hy
    have : y = x &&& z := by simpa [Std.lift] using hy.symm
    rw [this, UScalar.val_and]
    exact Nat.and_le_left
  have h4 := write4_work octets report
  have h6 := write6_work octets
  have hr : ∀ better src dst (s : Slice U8),
      s.length ≤ min (octets.length + 96) 1280 →
      Bounded (fictionet_router.Counted.message.write_redirect octets better src dst s)
        (400 + 3 * min (octets.length + 96) 1280 +
         fictionet_router.Counted.message.outgoing.cost +
         fictionet_codec.Counted.emit.room.cost +
         ndpPutRedirectBound (min (octets.length + 16) 1200)) := by
    intro better src dst s hs
    refine (write_redirect_work octets better src dst s).mono ?_
    unfold ndpPutRedirectBound
    have hle : min (s.length - 80) 1200 ≤ min (octets.length + 16) 1200 := by omega
    have hmul := Nat.mul_le_mul_right (feedStepCost + viewIterCost) hle
    omega
  have hidxm1280 : ∀ (a : Array U8 1280#usize) (r : core.ops.range.RangeTo Usize)
      (s : Slice U8) (back : Slice U8 → Array U8 1280#usize),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        a r = ok (s, back) → s.length = r.end.val ∧ s.length ≤ 1280 := by
    intro a r s back h
    unfold core.array.Array.index_mut at h
    obtain ⟨⟨x, k⟩, hp, heq⟩ := Counted.bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at heq
    rw [← heq.1]
    have hs : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) a.to_slice r = ok (x, k) := hp
    have hlen := Counted.len_index_mut_range_to hs
    have hle := Counted.len_le_index_mut_range_to hs
    exact ⟨hlen.1, by simpa [Array.length_to_slice] using hle⟩
  unfold fictionet_router.Counted.message.write messageWriteBoundOf
  bound_done_split

theorem write_work (octets : Slice U8) (report : message.Report)
    (ends : fictionet_core.addresses.Address × fictionet_core.addresses.Address)
    (mtu : Usize) (identification : U16) (out : Array U8 1280#usize) :
    Bounded (fictionet_router.Counted.message.write octets report ends mtu identification out)
      messageWriteBound := by
  refine (write_work_le octets report ends mtu identification out).mono ?_
  unfold messageWriteBound messageWriteBoundOf ndpPutRedirectBound
  have hle : min (octets.length + 16) 1200 ≤ min (1200 + 16) 1200 := by omega
  have hmul := Nat.mul_le_mul_right (feedStepCost + viewIterCost) hle
  omega

private theorem ipv4_write_run_len (p : Slice U8) (hdr : fictionet_proto_ip.ipv4.Outgoing)
    (b : Bool) (p1 : Slice U8) (c : Nat)
    (h : (fictionet_proto_ip.Counted.ipv4.write p hdr).run = ok ((b, p1), c)) :
    p1.length = p.length := by
  have he := (fictionet_proto_ip.Counted.ipv4.write.erase p hdr (b, p1)).2 ⟨c, h⟩
  obtain ⟨⟨b', p'⟩, hrun, hspec⟩ := Library.ok_of_spec (Ipv4Write.ipv4_header_write p hdr)
  rw [he] at hrun
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
  cases b with
  | true => exact hspec.2.2.1
  | false => exact congrArg Slice.length hspec.1

private theorem ipv6_write_run_len (p : Slice U8) (hdr : fictionet_proto_ip.ipv6.Outgoing)
    (b : Bool) (p1 : Slice U8) (c : Nat)
    (h : (fictionet_proto_ip.Counted.ipv6.write p hdr).run = ok ((b, p1), c)) :
    p1.length = p.length := by
  have he := (fictionet_proto_ip.Counted.ipv6.write.erase p hdr (b, p1)).2 ⟨c, h⟩
  let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
  obtain ⟨⟨b', p'⟩, hrun, hspec⟩ := Library.ok_of_spec (Ipv6Write.ipv6_header_write cfg p hdr)
  rw [he] at hrun
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
  cases b with
  | true => exact hspec.2.2.2.1
  | false => exact congrArg Slice.length hspec.1

theorem answer_echo_work (p : Slice U8) (me : fictionet_core.addresses.Address)
    (identification : U16) :
    Bounded (fictionet_router.Counted.message.answer_echo p me identification)
      (fictionet_router.Counted.options.quad.cost +
       fictionet_router.Counted.message.outgoing.cost + 350 + p.length) := by
  unfold fictionet_router.Counted.message.answer_echo
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases me with
  | V4 _ =>
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    refine Bounded.bind_sub (fictionet_router.Counted.options.quad.bounded p 12#usize)
      (fun _ _ _ => ?_) (by omega)
    refine Bounded.bind_lift fun _ _ => ?_
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.ipv4.write.work p _)
      (fun p0 c0 hp0 => ?_) (by omega)
    rcases p0 with ⟨b0, p1⟩; dsimp only
    have hp1_len : p1.length = p.length := ipv4_write_run_len p _ b0 p1 c0 hp0
    refine Bounded.bind_lift fun p2 hp2 => ?_
    rcases p2 with ⟨msg0, _⟩; dsimp only
    have hmsg0_le : msg0.length ≤ p.length := by
      have := Counted.len_le_index_mut_range_from hp2; omega
    refine Bounded.bind_lift fun msg1 hmsg1 => ?_
    have hmsg1_len := Effect.Common.slice_update_len hmsg1
    refine Bounded.bind_lift fun msg2 hmsg2 => ?_
    have hmsg2_len := Effect.Common.slice_update_len hmsg2
    refine Bounded.bind_sub
      ((icmp_seal4_tight msg2).mono (by omega : msg2.length + 145 ≤ p.length + 145))
      (fun p3 _ _ => ?_) (by omega)
    rcases p3 with ⟨_, _⟩; dsimp only
    exact Bounded.pure_le _ _
  | V6 _ =>
    refine Bounded.bind_sub (fictionet_proto_ip.Counted.ipv6.fixed_uniform p)
      (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some h =>
      refine Bounded.bind_lift fun me2 _ => Bounded.bind_lift fun _ _ =>
        Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
        Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
      refine Bounded.bind_sub
        (fictionet_router.Counted.message.outgoing.bounded me2 h.source message.HOPS)
        (fun o1 _ _ => ?_) (by omega)
      refine Bounded.bind_sub (fictionet_proto_ip.Counted.ipv6.write.work p _)
        (fun p0 c0 hp0 => ?_) (by omega)
      rcases p0 with ⟨b0, p1⟩; dsimp only
      have hp1_len : p1.length = p.length := ipv6_write_run_len p _ b0 p1 c0 hp0
      refine Bounded.bind_lift fun p2 hp2 => ?_
      rcases p2 with ⟨msg0, _⟩; dsimp only
      have hmsg0_le : msg0.length ≤ p.length := by
        have := Counted.len_le_index_mut_range_from hp2; omega
      refine Bounded.bind_lift fun msg1 hmsg1 => ?_
      have hmsg1_len := Effect.Common.slice_update_len hmsg1
      refine Bounded.bind_lift fun msg2 hmsg2 => ?_
      have hmsg2_len := Effect.Common.slice_update_len hmsg2
      refine Bounded.bind_sub
        ((icmp_seal6_tight me2 h.source msg2).mono (by omega : msg2.length + 170 ≤ p.length + 170))
        (fun p3 _ _ => ?_) (by omega)
      rcases p3 with ⟨_, _⟩; dsimp only
      exact Bounded.pure_le _ _

end RouterProofs.Work.Message
