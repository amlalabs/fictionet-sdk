import FictionetLayerUdp.Groups.not_single_host
import UdpLayer.Effect.NotSingleHost
import Library

/-! # `unanswerable`, the one place proofs read it

`unanswerable source destination d` decides whether an incoming datagram may
not receive an ICMP Port Unreachable reply: because `destination` is a group
or directed broadcast address, the link delivery was non-unicast, or `source`
is `not_single_host`.

`unanswerable_effect` states its run as `UnanswerableRun`, summing the call
step with `group4`/`group6` and `not_single_host`. This is the only file that
unfolds `unanswerable`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether a link delivery classification is unicast. -/
def linkIsUnicast : fictionet_interface_packets.LinkCast → Bool
  | .Unicast => true
  | .Multicast => false
  | .Broadcast => false

/-- What a run of `unanswerable` answers and the steps it takes. -/
inductive UnanswerableRun (source : fictionet_core.addresses.Address) :
    fictionet_core.addresses.Address →
    fictionet_interface_datagrams.Datagram (Slice U8) → Bool → Nat → Prop
  /-- IPv4 destination: runs `group4` on destination and `not_single_host` on source. -/
  | v4 {dst : Std.Array U8 4#usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {grp nsh : Bool} {w_nsh : Nat}
      (group : group4 (core.num.U32.from_be_bytes dst) = ok grp)
      (not_single_run : NotSingleHostRun source d nsh w_nsh) :
      UnanswerableRun source (.V4 dst) d
        (((grp || d.directed_broadcast) || (¬ linkIsUnicast d.link)) || nsh)
        (1 + 1 + w_nsh)
  /-- IPv6 destination: runs `group6` on destination and `not_single_host` on source. -/
  | v6 {dst : Std.Array U8 16#usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
      {grp nsh : Bool} {w_nsh : Nat}
      (group : group6 (core.num.U128.from_be_bytes dst) = ok grp)
      (not_single_run : NotSingleHostRun source d nsh w_nsh) :
      UnanswerableRun source (.V6 dst) d
        (((grp || d.directed_broadcast) || (¬ linkIsUnicast d.link)) || nsh)
        (1 + 1 + w_nsh)

/-- Every run of `unanswerable` produces the same boolean and step count. -/
theorem UnanswerableRun.det {source destination : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : UnanswerableRun source destination d b1 s1)
    (r2 : UnanswerableRun source destination d b2 s2) :
    b1 = b2 ∧ s1 = s2 := by
  match r1 with
  | .v4 (group := hg1) (not_single_run := hn1) =>
    match r2 with
    | .v4 (group := hg2) (not_single_run := hn2) =>
      rw [hg1, Result.ok.injEq] at hg2; subst hg2
      obtain ⟨rfl, rfl⟩ := NotSingleHostRun.det hn1 hn2
      exact ⟨rfl, rfl⟩
  | .v6 (group := hg1) (not_single_run := hn1) =>
    match r2 with
    | .v6 (group := hg2) (not_single_run := hn2) =>
      rw [hg1, Result.ok.injEq] at hg2; subst hg2
      obtain ⟨rfl, rfl⟩ := NotSingleHostRun.det hn1 hn2
      exact ⟨rfl, rfl⟩

private theorem datagram_with_link_eq {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {lc : fictionet_interface_packets.LinkCast} (h : d.link = lc) :
    { d with link := lc } = d := by
  cases d
  simp only at h
  subst h
  rfl

theorem unanswerable_to_run {source destination : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {out : Bool}
    (h : unanswerable source destination d = ok out) :
    UnanswerableRun source destination d out (1 + 1 + (1 + 1)) := by
  unfold unanswerable at h
  obtain ⟨grp, hgrp, h1⟩ := Library.bind_ok_inv h
  have h1' : (do
      let b1 ← not_single_host source d
      ok (((grp || d.directed_broadcast) || (¬ linkIsUnicast d.link)) || b1)) = ok out := by
    cases hlk : d.link <;>
      simp only [hlk, linkIsUnicast, bind_ok, uncurry_apply_pair, datagram_with_link_eq hlk] at h1 ⊢ <;>
      exact h1
  obtain ⟨nsh, hnsh, hret⟩ := Library.bind_ok_inv h1'
  have hrn := not_single_host_to_run hnsh
  have hout := Result.ok.injEq.mp hret
  subst hout
  cases destination with
  | V4 dst =>
    simp only [lift, bind_ok] at hgrp
    exact .v4 hgrp hrn
  | V6 dst =>
    simp only [lift, bind_ok] at hgrp
    exact .v6 hgrp hrn

theorem unanswerable_of_run {source destination : fictionet_core.addresses.Address}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} {out : Bool} {steps : Nat}
    (run : UnanswerableRun source destination d out steps) :
    unanswerable source destination d = ok out := by
  unfold unanswerable
  match run with
  | .v4 (group := hg) (not_single_run := hrn) =>
    simp only [lift, bind_ok]
    rw [hg, bind_ok]
    cases hlk : d.link <;>
      simp only [linkIsUnicast, bind_ok, uncurry_apply_pair, datagram_with_link_eq hlk] <;>
      rw [not_single_host_of_run hrn, bind_ok] <;>
      rfl
  | .v6 (group := hg) (not_single_run := hrn) =>
    simp only [lift, bind_ok]
    rw [hg, bind_ok]
    cases hlk : d.link <;>
      simp only [linkIsUnicast, bind_ok, uncurry_apply_pair, datagram_with_link_eq hlk] <;>
      rw [not_single_host_of_run hrn, bind_ok] <;>
      rfl

/-- `unanswerable` returns `out` if and only if an `UnanswerableRun` yields `out`. -/
theorem unanswerable_effect (source destination : fictionet_core.addresses.Address)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (out : Bool) :
    unanswerable source destination d = ok out ↔
      UnanswerableRun source destination d out (1 + 1 + (1 + 1)) :=
  ⟨unanswerable_to_run, unanswerable_of_run⟩

end UdpEffect
