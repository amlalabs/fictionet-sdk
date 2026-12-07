import FictionetLayerTcp.Groups.output_Conn_sendable_unsent
import Library

/-! # `Conn::sendable_unsent`, the one place proofs read it

`sendable_unsent` chooses how many bytes of `unsent` may be sent right now
under the send window, cwnd, Nagle, and sender SWS avoidance rules: on the fast
path (`next = una ∧ unsent ≤ window`) it takes `min (min cwnd unsent) mss`;
otherwise it computes `usable` and `both = min unsent usable` and sends
`min both mss` when the Nagle/SWS guard passes or `0` when held back.

`sendable_unsent_effect` states all three outcomes as `SendableUnsentRun`. This
is the only file that unfolds `output.Conn.sendable_unsent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Fast-path guard of `sendable_unsent`. -/
def sendableFastGuard (self : conn.Conn B E) (unsent : U64) : Bool :=
  decide (self.incarnation.send.next = self.incarnation.send.una) &&
    decide (unsent ≤ self.incarnation.send.window)

/-- Nagle and sender SWS release guard on the general branch of `sendable_unsent`. -/
def sendableAllowGuard (self : conn.Conn B E) (unsent mss usable both doubled : U64) : Bool :=
  let nagleOff := match self.settings.nagle with | .On => false | .Off => true
  let noUnack := decide (self.incarnation.send.next = self.incarnation.send.una)
  (((decide (both ≥ mss) || ((nagleOff || noUnack) && decide (unsent ≤ usable))) ||
    ((nagleOff || noUnack) && decide (doubled ≥ self.incarnation.send.max_window))) ||
    decide (self.incarnation.send.next < self.incarnation.send.max))

/-- What a run of `sendable_unsent` answers. -/
inductive SendableUnsentRun (self : conn.Conn B E) (unsent mss : U64) : U64 → Prop
  | fast {cmin out : U64}
      (fast_guard : sendableFastGuard self unsent = true)
      (cwnd_ok : seq.min64 self.incarnation.congestion.cwnd unsent = ok cmin)
      (mss_ok : seq.min64 cmin mss = ok out) :
      SendableUnsentRun self unsent mss out
  | allowed {window rightEdge usable both doubled out : U64}
      (not_fast : sendableFastGuard self unsent = false)
      (win_ok : seq.min64 self.incarnation.send.window self.incarnation.congestion.cwnd =
        ok window)
      (edge_ok : self.incarnation.send.una + window = ok rightEdge)
      (usable_ok : seq.sub0 rightEdge self.incarnation.send.next = ok usable)
      (both_ok : seq.min64 unsent usable = ok both)
      (double_ok : 2#u64 * both = ok doubled)
      (allow : sendableAllowGuard self unsent mss usable both doubled = true)
      (mss_ok : seq.min64 both mss = ok out) :
      SendableUnsentRun self unsent mss out
  | held {window rightEdge usable both doubled : U64}
      (not_fast : sendableFastGuard self unsent = false)
      (win_ok : seq.min64 self.incarnation.send.window self.incarnation.congestion.cwnd =
        ok window)
      (edge_ok : self.incarnation.send.una + window = ok rightEdge)
      (usable_ok : seq.sub0 rightEdge self.incarnation.send.next = ok usable)
      (both_ok : seq.min64 unsent usable = ok both)
      (double_ok : 2#u64 * both = ok doubled)
      (deny : sendableAllowGuard self unsent mss usable both doubled = false) :
      SendableUnsentRun self unsent mss 0#u64

/-- `SendableUnsentRun` is deterministic. -/
theorem SendableUnsentRun.det {self : conn.Conn B E} {unsent mss r1 r2 : U64}
    (h1 : SendableUnsentRun self unsent mss r1)
    (h2 : SendableUnsentRun self unsent mss r2) : r1 = r2 := by
  match h1, h2 with
  | .fast (cwnd_ok := hc1) (mss_ok := hm1) ..,
    .fast (cwnd_ok := hc2) (mss_ok := hm2) .. =>
    rw [hc1, Result.ok.injEq] at hc2; subst hc2
    rw [hm1, Result.ok.injEq] at hm2; exact hm2
  | .fast (fast_guard := hf) .., .allowed (not_fast := hn) ..
  | .fast (fast_guard := hf) .., .held (not_fast := hn) ..
  | .allowed (not_fast := hn) .., .fast (fast_guard := hf) ..
  | .held (not_fast := hn) .., .fast (fast_guard := hf) .. =>
    rw [hf] at hn; cases hn
  | .allowed (win_ok := hw1) (edge_ok := he1) (usable_ok := hu1) (both_ok := hb1)
      (mss_ok := hm1) ..,
    .allowed (win_ok := hw2) (edge_ok := he2) (usable_ok := hu2) (both_ok := hb2)
      (mss_ok := hm2) .. =>
    rw [hw1, Result.ok.injEq] at hw2; subst hw2
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hb1, Result.ok.injEq] at hb2; subst hb2
    rw [hm1, Result.ok.injEq] at hm2; exact hm2
  | .allowed (win_ok := hw1) (edge_ok := he1) (usable_ok := hu1) (both_ok := hb1)
      (double_ok := hd1) (allow := ha) ..,
    .held (win_ok := hw2) (edge_ok := he2) (usable_ok := hu2) (both_ok := hb2)
      (double_ok := hd2) (deny := hdn) ..
  | .held (win_ok := hw2) (edge_ok := he2) (usable_ok := hu2) (both_ok := hb2)
      (double_ok := hd2) (deny := hdn) ..,
    .allowed (win_ok := hw1) (edge_ok := he1) (usable_ok := hu1) (both_ok := hb1)
      (double_ok := hd1) (allow := ha) .. =>
    rw [hw1, Result.ok.injEq] at hw2; subst hw2
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rw [hb1, Result.ok.injEq] at hb2; subst hb2
    rw [hd1, Result.ok.injEq] at hd2; subst hd2
    rw [ha] at hdn; cases hdn
  | .held .., .held .. => rfl

theorem sendable_unsent_to_run {self : conn.Conn B E} {unsent mss out : U64}
    (h : output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok out) :
    SendableUnsentRun self unsent mss out := by
  unfold output.Conn.sendable_unsent at h
  cases hf : sendableFastGuard self unsent with
  | true =>
    have hf' : (decide (self.incarnation.send.next = self.incarnation.send.una) &&
        decide (unsent ≤ self.incarnation.send.window)) = true := hf
    simp only [hf', ↓reduceIte] at h
    obtain ⟨cmin, hc, hm⟩ := Library.bind_ok_inv h
    exact .fast hf hc hm
  | false =>
    have hf' : (decide (self.incarnation.send.next = self.incarnation.send.una) &&
        decide (unsent ≤ self.incarnation.send.window)) = false := hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨window, hwin, h1⟩ := Library.bind_ok_inv h
    obtain ⟨rightEdge, hedge, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨usable, husable, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨both, hboth, h4⟩ := Library.bind_ok_inv h3
    cases hn : self.settings.nagle with
    | On =>
      rw [hn] at h4
      simp only [bind_ok] at h4
      obtain ⟨doubled, hdoub, h5⟩ := Library.bind_ok_inv h4
      cases ha : sendableAllowGuard self unsent mss usable both doubled with
      | true =>
        have ha' : ((((decide (both ≥ mss) || ((false || decide (self.incarnation.send.next =
            self.incarnation.send.una)) && decide (unsent ≤ usable))) ||
            ((false || decide (self.incarnation.send.next = self.incarnation.send.una)) &&
            decide (doubled ≥ self.incarnation.send.max_window))) ||
            decide (self.incarnation.send.next < self.incarnation.send.max))) = true := by
          simpa [sendableAllowGuard, hn] using ha
        simp only [ha', ↓reduceIte] at h5
        exact .allowed hf hwin hedge husable hboth hdoub ha h5
      | false =>
        have ha' : ((((decide (both ≥ mss) || ((false || decide (self.incarnation.send.next =
            self.incarnation.send.una)) && decide (unsent ≤ usable))) ||
            ((false || decide (self.incarnation.send.next = self.incarnation.send.una)) &&
            decide (doubled ≥ self.incarnation.send.max_window))) ||
            decide (self.incarnation.send.next < self.incarnation.send.max))) = false := by
          simpa [sendableAllowGuard, hn] using ha
        simp only [ha', Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h5
        subst h5
        exact .held hf hwin hedge husable hboth hdoub ha
    | Off =>
      rw [hn] at h4
      simp only [bind_ok] at h4
      obtain ⟨doubled, hdoub, h5⟩ := Library.bind_ok_inv h4
      cases ha : sendableAllowGuard self unsent mss usable both doubled with
      | true =>
        have ha' : ((((decide (both ≥ mss) || ((true || decide (self.incarnation.send.next =
            self.incarnation.send.una)) && decide (unsent ≤ usable))) ||
            ((true || decide (self.incarnation.send.next = self.incarnation.send.una)) &&
            decide (doubled ≥ self.incarnation.send.max_window))) ||
            decide (self.incarnation.send.next < self.incarnation.send.max))) = true := by
          simpa [sendableAllowGuard, hn] using ha
        simp only [ha', ↓reduceIte] at h5
        exact .allowed hf hwin hedge husable hboth hdoub ha h5
      | false =>
        have ha' : ((((decide (both ≥ mss) || ((true || decide (self.incarnation.send.next =
            self.incarnation.send.una)) && decide (unsent ≤ usable))) ||
            ((true || decide (self.incarnation.send.next = self.incarnation.send.una)) &&
            decide (doubled ≥ self.incarnation.send.max_window))) ||
            decide (self.incarnation.send.next < self.incarnation.send.max))) = false := by
          simpa [sendableAllowGuard, hn] using ha
        simp only [ha', Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h5
        subst h5
        exact .held hf hwin hedge husable hboth hdoub ha

theorem sendable_unsent_of_run {self : conn.Conn B E} {unsent mss out : U64}
    (run : SendableUnsentRun self unsent mss out) :
    output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok out := by
  unfold output.Conn.sendable_unsent
  match run with
  | .fast (fast_guard := hf) (cwnd_ok := hc) (mss_ok := hm) =>
    have hf' : (decide (self.incarnation.send.next = self.incarnation.send.una) &&
        decide (unsent ≤ self.incarnation.send.window)) = true := hf
    simp only [hf', ↓reduceIte]
    rw [hc, bind_ok]
    exact hm
  | .allowed (usable := usable) (both := both) (doubled := doubled)
      (not_fast := hf) (win_ok := hwin) (edge_ok := hedge) (usable_ok := husable)
      (both_ok := hboth) (double_ok := hdoub) (allow := ha) (mss_ok := hm) =>
    have hf' : (decide (self.incarnation.send.next = self.incarnation.send.una) &&
        decide (unsent ≤ self.incarnation.send.window)) = false := hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    rw [hwin, bind_ok, hedge, bind_ok, husable, bind_ok, hboth, bind_ok]
    cases hn : self.settings.nagle with
    | On =>
      simp only [bind_ok]
      rw [hdoub, bind_ok]
      have ha' : ((((decide (both ≥ mss) || ((false || decide (self.incarnation.send.next =
          self.incarnation.send.una)) && decide (unsent ≤ usable))) ||
          ((false || decide (self.incarnation.send.next = self.incarnation.send.una)) &&
          decide (doubled ≥ self.incarnation.send.max_window))) ||
          decide (self.incarnation.send.next < self.incarnation.send.max))) = true := by
        simpa [sendableAllowGuard, hn] using ha
      simp only [ha', ↓reduceIte]
      exact hm
    | Off =>
      simp only [bind_ok]
      rw [hdoub, bind_ok]
      have ha' : ((((decide (both ≥ mss) || ((true || decide (self.incarnation.send.next =
          self.incarnation.send.una)) && decide (unsent ≤ usable))) ||
          ((true || decide (self.incarnation.send.next = self.incarnation.send.una)) &&
          decide (doubled ≥ self.incarnation.send.max_window))) ||
          decide (self.incarnation.send.next < self.incarnation.send.max))) = true := by
        simpa [sendableAllowGuard, hn] using ha
      simp only [ha', ↓reduceIte]
      exact hm
  | .held (usable := usable) (both := both) (doubled := doubled)
      (not_fast := hf) (win_ok := hwin) (edge_ok := hedge) (usable_ok := husable)
      (both_ok := hboth) (double_ok := hdoub) (deny := ha) =>
    have hf' : (decide (self.incarnation.send.next = self.incarnation.send.una) &&
        decide (unsent ≤ self.incarnation.send.window)) = false := hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte]
    rw [hwin, bind_ok, hedge, bind_ok, husable, bind_ok, hboth, bind_ok]
    cases hn : self.settings.nagle with
    | On =>
      simp only [bind_ok]
      rw [hdoub, bind_ok]
      have ha' : ((((decide (both ≥ mss) || ((false || decide (self.incarnation.send.next =
          self.incarnation.send.una)) && decide (unsent ≤ usable))) ||
          ((false || decide (self.incarnation.send.next = self.incarnation.send.una)) &&
          decide (doubled ≥ self.incarnation.send.max_window))) ||
          decide (self.incarnation.send.next < self.incarnation.send.max))) = false := by
        simpa [sendableAllowGuard, hn] using ha
      simp only [ha', Bool.false_eq_true, ↓reduceIte]
    | Off =>
      simp only [bind_ok]
      rw [hdoub, bind_ok]
      have ha' : ((((decide (both ≥ mss) || ((true || decide (self.incarnation.send.next =
          self.incarnation.send.una)) && decide (unsent ≤ usable))) ||
          ((true || decide (self.incarnation.send.next = self.incarnation.send.una)) &&
          decide (doubled ≥ self.incarnation.send.max_window))) ||
          decide (self.incarnation.send.next < self.incarnation.send.max))) = false := by
        simpa [sendableAllowGuard, hn] using ha
      simp only [ha', Bool.false_eq_true, ↓reduceIte]

/-- The effect lemma of `sendable_unsent`, the only proof that unfolds it. -/
theorem sendable_unsent_effect (self : conn.Conn B E) (unsent mss out : U64) :
    output.Conn.sendable_unsent iR iM eR eM self unsent mss = ok out ↔
      SendableUnsentRun self unsent mss out :=
  ⟨sendable_unsent_to_run iR iM eR eM, sendable_unsent_of_run iR iM eR eM⟩

end TcpEffect
