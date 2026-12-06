module

public import FictionetProtoUdp.Groups.datagram_may_omit_checksum
import Library

/-! # `datagram::may_omit_checksum`, the one place proofs read it

`may_omit_checksum` forbids omitting a checksum when `require_checksum` is
`Required`; under `Default`, IPv4 follows `ipv4_checksum`, and IPv6 checks
whether the sender and receiver share a tunnel protocol on either the source
or destination port.

`may_omit_checksum_effect` states every outcome as `MayOmitChecksumRun`,
carrying the one step the call takes. This is the only file that unfolds
`datagram.may_omit_checksum`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The IPv6 tunnel-protocol matching check in `may_omit_checksum`. -/
inductive MayOmitV6Run {T : Type} (inst : datagram.SendTunnels T) (tunnels : T)
    (source_port destination_port : Std.U16) : Bool → Prop
  | no_recv
      (recv_none : inst.receiver_protocol tunnels destination_port = ok none) :
      MayOmitV6Run inst tunnels source_port destination_port false
  | src_matched {recv_proto send_proto : Std.U32}
      (recv_some : inst.receiver_protocol tunnels destination_port = ok (some recv_proto))
      (send_src : inst.sender_protocol tunnels source_port = ok (some send_proto))
      (same_proto : send_proto = recv_proto) :
      MayOmitV6Run inst tunnels source_port destination_port true
  | dst_checked {recv_proto : Std.U32} {src_opt dst_opt : Option Std.U32}
      (recv_some : inst.receiver_protocol tunnels destination_port = ok (some recv_proto))
      (send_src : inst.sender_protocol tunnels source_port = ok src_opt)
      (src_no_match : src_opt ≠ some recv_proto)
      (send_dst : inst.sender_protocol tunnels destination_port = ok dst_opt) :
      MayOmitV6Run inst tunnels source_port destination_port (decide (dst_opt = some recv_proto))

/-- What a run of `datagram::may_omit_checksum` answers and the step it takes. -/
inductive MayOmitChecksumRun {T : Type} (inst : datagram.SendTunnels T)
    (context : datagram.SendContext) (tunnels : T)
    (source_port destination_port : Std.U16) : Bool → Nat → Prop
  | required
      (is_required : context.require_checksum = .Required) :
      MayOmitChecksumRun inst context tunnels source_port destination_port false 1
  | v4_on {source destination : Std.Array U8 4#usize}
      (is_default : context.require_checksum = .Default)
      (is_v4 : context.addresses = .V4 source destination)
      (is_on : context.ipv4_checksum = .On) :
      MayOmitChecksumRun inst context tunnels source_port destination_port false 1
  | v4_off {source destination : Std.Array U8 4#usize}
      (is_default : context.require_checksum = .Default)
      (is_v4 : context.addresses = .V4 source destination)
      (is_off : context.ipv4_checksum = .Off) :
      MayOmitChecksumRun inst context tunnels source_port destination_port true 1
  | v6 {source destination : Std.Array U8 16#usize} {out : Bool}
      (is_default : context.require_checksum = .Default)
      (is_v6 : context.addresses = .V6 source destination)
      (v6_check : MayOmitV6Run inst tunnels source_port destination_port out) :
      MayOmitChecksumRun inst context tunnels source_port destination_port out 1

private theorem may_omit_v6_det {T : Type} {inst : datagram.SendTunnels T} {tunnels : T}
    {source_port destination_port : Std.U16} {o1 o2 : Bool}
    (r1 : MayOmitV6Run inst tunnels source_port destination_port o1)
    (r2 : MayOmitV6Run inst tunnels source_port destination_port o2) : o1 = o2 := by
  match r1, r2 with
  | .no_recv .., .no_recv .. => rfl
  | .no_recv (recv_none := h1), .src_matched (recv_some := h2) .. =>
    rw [h1, Result.ok.injEq] at h2; cases h2
  | .no_recv (recv_none := h1), .dst_checked (recv_some := h2) .. =>
    rw [h1, Result.ok.injEq] at h2; cases h2
  | .src_matched (recv_some := h1) .., .no_recv (recv_none := h2) =>
    rw [h1, Result.ok.injEq] at h2; cases h2
  | .src_matched .., .src_matched .. => rfl
  | .src_matched (recv_some := hr1) (send_src := hs1) (same_proto := heq1),
    .dst_checked (recv_some := hr2) (send_src := hs2) (src_no_match := hne2) .. =>
    rw [hr1, Result.ok.injEq, Option.some.injEq] at hr2; subst hr2
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    exact absurd (congrArg some heq1) hne2
  | .dst_checked (recv_some := h1) .., .no_recv (recv_none := h2) =>
    rw [h1, Result.ok.injEq] at h2; cases h2
  | .dst_checked (recv_some := hr1) (send_src := hs1) (src_no_match := hne1) ..,
    .src_matched (recv_some := hr2) (send_src := hs2) (same_proto := heq2) =>
    rw [hr1, Result.ok.injEq, Option.some.injEq] at hr2; subst hr2
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    exact absurd (congrArg some heq2) hne1
  | .dst_checked (recv_some := hr1) (send_dst := hd1) ..,
    .dst_checked (recv_some := hr2) (send_dst := hd2) .. =>
    rw [hr1, Result.ok.injEq, Option.some.injEq] at hr2; subst hr2
    rw [hd1, Result.ok.injEq] at hd2; subst hd2
    rfl

/-- Every run of `datagram::may_omit_checksum` produces the same result and step count. -/
theorem MayOmitChecksumRun.det {T : Type} {inst : datagram.SendTunnels T}
    {context : datagram.SendContext} {tunnels : T}
    {source_port destination_port : Std.U16} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : MayOmitChecksumRun inst context tunnels source_port destination_port out1 s1)
    (r2 : MayOmitChecksumRun inst context tunnels source_port destination_port out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .required .., .required .. => exact ⟨rfl, rfl⟩
  | .required (is_required := h1), .v4_on (is_default := h2) .. => rw [h1] at h2; cases h2
  | .required (is_required := h1), .v4_off (is_default := h2) .. => rw [h1] at h2; cases h2
  | .required (is_required := h1), .v6 (is_default := h2) .. => rw [h1] at h2; cases h2
  | .v4_on (is_default := h1) .., .required (is_required := h2) => rw [h1] at h2; cases h2
  | .v4_on .., .v4_on .. => exact ⟨rfl, rfl⟩
  | .v4_on (is_on := h1) .., .v4_off (is_off := h2) .. => rw [h1] at h2; cases h2
  | .v4_on (is_v4 := h1) .., .v6 (is_v6 := h2) .. => rw [h1] at h2; cases h2
  | .v4_off (is_default := h1) .., .required (is_required := h2) => rw [h1] at h2; cases h2
  | .v4_off (is_off := h1) .., .v4_on (is_on := h2) .. => rw [h1] at h2; cases h2
  | .v4_off .., .v4_off .. => exact ⟨rfl, rfl⟩
  | .v4_off (is_v4 := h1) .., .v6 (is_v6 := h2) .. => rw [h1] at h2; cases h2
  | .v6 (is_default := h1) .., .required (is_required := h2) => rw [h1] at h2; cases h2
  | .v6 (is_v6 := h1) .., .v4_on (is_v4 := h2) .. => rw [h1] at h2; cases h2
  | .v6 (is_v6 := h1) .., .v4_off (is_v4 := h2) .. => rw [h1] at h2; cases h2
  | .v6 (v6_check := hv1) .., .v6 (v6_check := hv2) .. =>
    exact ⟨may_omit_v6_det hv1 hv2, rfl⟩

theorem may_omit_checksum_to_run {T : Type} {inst : datagram.SendTunnels T}
    {context : datagram.SendContext} {tunnels : T}
    {source_port destination_port : Std.U16} {out : Bool}
    (h : datagram.may_omit_checksum inst context tunnels source_port destination_port = ok out) :
    MayOmitChecksumRun inst context tunnels source_port destination_port out 1 := by
  unfold datagram.may_omit_checksum at h
  cases hreq : context.require_checksum with
  | Required =>
    rw [hreq] at h
    simp only [bind_ok, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .required hreq
  | Default =>
    rw [hreq] at h
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    cases ha : context.addresses with
    | V4 source destination =>
      rw [ha] at h
      cases hv4 : context.ipv4_checksum with
      | On =>
        rw [hv4] at h
        have hout := Result.ok.injEq.mp h
        subst hout
        exact .v4_on hreq ha hv4
      | Off =>
        rw [hv4] at h
        have hout := Result.ok.injEq.mp h
        subst hout
        exact .v4_off hreq ha hv4
    | V6 source destination =>
      rw [ha] at h
      obtain ⟨o, ho, h1⟩ := Library.bind_ok_inv h
      cases o with
      | none =>
        have hout := Result.ok.injEq.mp h1
        subst hout
        exact .v6 hreq ha (.no_recv ho)
      | some recv_proto =>
        obtain ⟨o1, ho1, h2⟩ := Library.bind_ok_inv h1
        cases o1 with
        | none =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨o2, ho2, h3⟩ := Library.bind_ok_inv h2
          cases o2 with
          | none =>
            have hout := Result.ok.injEq.mp h3
            subst hout
            exact .v6 hreq ha (.dst_checked ho ho1 (by simp) ho2)
          | some send_proto =>
            have hout := Result.ok.injEq.mp h3
            subst hout
            have heq : decide (send_proto = recv_proto) = decide (some send_proto = some recv_proto) := by
              simp
            rw [heq]
            exact .v6 hreq ha (.dst_checked ho ho1 (by simp) ho2)
        | some send_proto =>
          simp only [bind_ok] at h2
          by_cases hsp : send_proto = recv_proto
          · simp only [hsp, decide_true, ↓reduceIte, Result.ok.injEq] at h2
            subst h2
            exact .v6 hreq ha (.src_matched ho ho1 hsp)
          · simp only [hsp, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨o2, ho2, h3⟩ := Library.bind_ok_inv h2
            have hne : some send_proto ≠ some recv_proto := fun e => hsp (Option.some.inj e)
            cases o2 with
            | none =>
              have hout := Result.ok.injEq.mp h3
              subst hout
              exact .v6 hreq ha (.dst_checked ho ho1 hne ho2)
            | some send_proto2 =>
              have hout := Result.ok.injEq.mp h3
              subst hout
              have heq : decide (send_proto2 = recv_proto) =
                  decide (some send_proto2 = some recv_proto) := by simp
              rw [heq]
              exact .v6 hreq ha (.dst_checked ho ho1 hne ho2)

theorem may_omit_checksum_of_run {T : Type} {inst : datagram.SendTunnels T}
    {context : datagram.SendContext} {tunnels : T}
    {source_port destination_port : Std.U16} {out : Bool} {steps : Nat}
    (run : MayOmitChecksumRun inst context tunnels source_port destination_port out steps) :
    datagram.may_omit_checksum inst context tunnels source_port destination_port = ok out := by
  unfold datagram.may_omit_checksum
  match run with
  | .required (is_required := hreq) =>
    rw [hreq]
    simp only [bind_ok, ↓reduceIte]
  | .v4_on (is_default := hreq) (is_v4 := ha) (is_on := hv4) =>
    rw [hreq]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ha, hv4]
  | .v4_off (is_default := hreq) (is_v4 := ha) (is_off := hv4) =>
    rw [hreq]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ha, hv4]
  | .v6 (is_default := hreq) (is_v6 := ha) (v6_check := hv6) =>
    rw [hreq]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ha]
    match hv6 with
    | .no_recv (recv_none := ho) =>
      rw [ho, bind_ok]
    | .src_matched (recv_some := ho) (send_src := ho1) (same_proto := hsp) =>
      rw [ho, bind_ok]
      dsimp only
      rw [ho1, bind_ok]
      simp only [bind_ok, hsp, decide_true, ↓reduceIte]
    | .dst_checked (recv_proto := recv_proto) (src_opt := src_opt) (dst_opt := dst_opt)
        (recv_some := ho) (send_src := ho1) (src_no_match := hne) (send_dst := ho2) =>
      rw [ho, bind_ok]
      dsimp only
      rw [ho1, bind_ok]
      cases src_opt with
      | none =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [ho2, bind_ok]
        cases dst_opt <;> simp
      | some sp =>
        have hne' : sp ≠ recv_proto := fun e => hne (congrArg some e)
        simp only [bind_ok, hne', decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ho2, bind_ok]
        cases dst_opt <;> simp

/-- `datagram::may_omit_checksum` returns `out` if and only if a
`MayOmitChecksumRun` yields `out`. -/
theorem may_omit_checksum_effect {T : Type} (inst : datagram.SendTunnels T)
    (context : datagram.SendContext) (tunnels : T)
    (source_port destination_port : Std.U16) (out : Bool) :
    datagram.may_omit_checksum inst context tunnels source_port destination_port = ok out ↔
      MayOmitChecksumRun inst context tunnels source_port destination_port out 1 :=
  ⟨may_omit_checksum_to_run, may_omit_checksum_of_run⟩

end ProtoUdpEffect
