import TcpLayer.Effect.Output.InitialSegmentsSent
import FictionetLayerTcp.Groups.output_Conn_sendable_counted
import FictionetLayerTcp.Groups.output_Conn_sendable_unsent
import FictionetLayerTcp.Groups.seq_min64
import FictionetLayerTcp.Groups.seq_sub0

/-! # `Conn::sendable_counted`, the one place proofs read it

`sendable_counted` runs `sendable_unsent`, calls `initial_segments_sent`, and
caps `text` at `seq.sub0 max next` when `una = iss + 1` outside fast recovery
with `iw_sent ≥ segments`.

`sendable_counted_effect` states both outcomes as `SendableCountedRun`. This is
the only file that unfolds `output.Conn.sendable_counted`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `sendable_counted` answers. -/
inductive SendableCountedRun (self : conn.Conn B E) (unsent mss : U64) : U64 → Prop
  | capped {text segments iss1 rem out : U64}
      (text_ok : output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok text)
      (seg_ok : (if sendableSingleIwSeg self then ok 1#u64
        else congestion.initial_window_segments self.incarnation.congestion.mss) = ok segments)
      (iss1_ok : self.incarnation.send.iss + 1#u64 = ok iss1)
      (cap_guard : sendableIwCapGuard self iss1 segments = true)
      (rem_ok : seq.sub0 self.incarnation.send.max self.incarnation.send.next = ok rem)
      (min_ok : seq.min64 text rem = ok out) :
      SendableCountedRun self unsent mss out
  | uncapped {text segments iss1 : U64}
      (text_ok : output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok text)
      (seg_ok : (if sendableSingleIwSeg self then ok 1#u64
        else congestion.initial_window_segments self.incarnation.congestion.mss) = ok segments)
      (iss1_ok : self.incarnation.send.iss + 1#u64 = ok iss1)
      (no_cap : sendableIwCapGuard self iss1 segments = false) :
      SendableCountedRun self unsent mss text

/-- `SendableCountedRun` is deterministic. -/
theorem SendableCountedRun.det {self : conn.Conn B E} {unsent mss r1 r2 : U64}
    (h1 : SendableCountedRun iR iM eR eM self unsent mss r1)
    (h2 : SendableCountedRun iR iM eR eM self unsent mss r2) : r1 = r2 := by
  match h1, h2 with
  | .capped (text_ok := ht1) (rem_ok := hr1) (min_ok := hm1) ..,
    .capped (text_ok := ht2) (rem_ok := hr2) (min_ok := hm2) .. =>
    rw [ht1, Result.ok.injEq] at ht2; subst ht2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hm1, Result.ok.injEq] at hm2; exact hm2
  | .capped (seg_ok := hs1) (iss1_ok := hi1) (cap_guard := hc) ..,
    .uncapped (seg_ok := hs2) (iss1_ok := hi2) (no_cap := hnc) ..
  | .uncapped (seg_ok := hs2) (iss1_ok := hi2) (no_cap := hnc) ..,
    .capped (seg_ok := hs1) (iss1_ok := hi1) (cap_guard := hc) .. =>
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rw [hi1, Result.ok.injEq] at hi2; subst hi2
    rw [hc] at hnc; cases hnc
  | .uncapped (text_ok := ht1) .., .uncapped (text_ok := ht2) .. =>
    rw [ht1, Result.ok.injEq] at ht2; exact ht2

theorem sendable_counted_to_run {self : conn.Conn B E} {unsent mss out : U64}
    (h : output.Conn.sendable_counted iR iM eR eM self unsent mss = ok out) :
    SendableCountedRun iR iM eR eM self unsent mss out := by
  unfold output.Conn.sendable_counted at h
  obtain ⟨text, htext, h1⟩ := Library.bind_ok_inv h
  obtain ⟨b, hb, h2⟩ := Library.bind_ok_inv h1
  rw [initial_segments_sent_eq] at hb
  obtain ⟨segments, hseg, hb1⟩ := Library.bind_ok_inv hb
  obtain ⟨iss1, hiss1, hb2⟩ := Library.bind_ok_inv hb1
  obtain rfl := Result.ok_injective hb2
  cases hcap : sendableIwCapGuard self iss1 segments with
  | true =>
    simp only [hcap, ↓reduceIte] at h2
    obtain ⟨rem, hrem, hmin⟩ := Library.bind_ok_inv h2
    exact .capped htext hseg hiss1 hcap hrem hmin
  | false =>
    simp only [hcap, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h2
    subst h2
    exact .uncapped htext hseg hiss1 hcap

theorem sendable_counted_of_run {self : conn.Conn B E} {unsent mss out : U64}
    (run : SendableCountedRun iR iM eR eM self unsent mss out) :
    output.Conn.sendable_counted iR iM eR eM self unsent mss = ok out := by
  unfold output.Conn.sendable_counted
  match run with
  | .capped (text_ok := htext) (seg_ok := hseg) (iss1_ok := hiss1)
      (cap_guard := hcap) (rem_ok := hrem) (min_ok := hmin) =>
    rw [htext, bind_ok, initial_segments_sent_eq, hseg, bind_ok, hiss1, bind_ok, bind_ok]
    simp only [hcap, ↓reduceIte]
    rw [hrem, bind_ok]
    exact hmin
  | .uncapped (text_ok := htext) (seg_ok := hseg) (iss1_ok := hiss1) (no_cap := hcap) =>
    rw [htext, bind_ok, initial_segments_sent_eq, hseg, bind_ok, hiss1, bind_ok, bind_ok]
    simp only [hcap, Bool.false_eq_true, ↓reduceIte]

/-- The effect lemma of `sendable_counted`, the only proof that unfolds it. -/
theorem sendable_counted_effect (self : conn.Conn B E) (unsent mss out : U64) :
    output.Conn.sendable_counted iR iM eR eM self unsent mss = ok out ↔
      SendableCountedRun iR iM eR eM self unsent mss out :=
  ⟨sendable_counted_to_run iR iM eR eM, sendable_counted_of_run iR iM eR eM⟩

end TcpEffect
