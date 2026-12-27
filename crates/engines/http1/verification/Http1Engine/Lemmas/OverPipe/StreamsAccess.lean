module
public import Http1Engine.Effect.OverPipe.OverNew
public import Http1Engine.Effect.OverPipe.StatusEnded
@[expose] public section

/-! # Stream adapter run accessors

Read the pipe-specific results of `Streams.Over.up_run` and
`Streams.Over.down_run` through named fields. -/

open Aeneas Aeneas.Std Result fictionet_interface_streams
open Machines.Streams

namespace Http1EngineOverPipe

variable {B : Type} (aR : core.convert.AsRef B (Slice U8)) (cB : core.clone.Clone B)

/-- What the adapter SENT, while no write was dropped, is a prefix of what was written. -/
theorem sendInv_prefix {o : over.Over pipe.End B}
    {sent : List U8} {ws : List (List U8)} (h : Streams.Over.SendInv aR o sent ws false) :
    sent <+: ws.flatten := by
  unfold Streams.Over.SendInv at h
  split at h
  · rw [h.2 rfl]
  · obtain ⟨ws₀, s₀, w, hbody⟩ := h.2
    have hws : ws = ws₀ ++ [w] := by revert hbody; simp only [and_imp]; intros; assumption
    have hsent : sent = s₀ ++ w.take o.done.val := by
      revert hbody; simp only [and_imp]; intros; assumption
    have hflat : s₀ = ws₀.flatten := by
      revert hbody; simp only [and_imp]; intro _ _ _ _ _ hf; exact hf trivial
    rw [hsent, hws, hflat]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)

/-- A refused SEND on a pipe end came after a CLOSE or an ABORT. -/
theorem refused_stopped_prefix {N : Usize} {p₀ : pipe.Pipe N} {e : pipe.End}
    {log : List (Side × Op)} {ops : List Op}
    (h₀ : pipe.Pipe.new N = ok p₀)
    (href : Streams.Over.Refused (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      pipe.Status.Insts.Fictionet_interface_streamsOverEnding p₀ e log ops) :
    ∃ pre, pre <+: ops ∧
      (Closed (atEnd (Streams.Pipe.side e) (log ++ Streams.Over.tagged (Streams.Pipe.side e) pre)) ∨
        ∃ y, (y, Op.abort) ∈ log ++ Streams.Over.tagged (Streams.Pipe.side e) pre) := by
  revert href
  simp only [Streams.Over.Refused, forall_exists_index]
  intro q₀ q pre t' n x c q' fr fr' back hbody
  have hpre' : pre <+: ops := by revert hbody; simp only [and_imp]; intros; assumption
  have hq₀ : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      (Streams.Over.Ends pipe.Status.Insts.Fictionet_interface_streamsOverEnding) p₀ q₀
      (log ++ Streams.Over.tagged (Streams.Pipe.side e) pre) := by
    revert hbody; simp only [and_imp]; intros; assumption
  have hw : (Streams.Pipe.inPlace N).writable_front_mut q₀ e = ok (some fr, back) := by
    revert hbody; simp only [and_imp]; intros; assumption
  have hl : fr'.length = fr.length := by revert hbody; simp only [and_imp]; intros; assumption
  have hn : n.val ≤ fr'.length := by revert hbody; simp only [and_imp]; intros; assumption
  have hq : q = back (some fr') := by revert hbody; simp only [and_imp]; intros; assumption
  have hc : (Streams.Pipe.calls N).call q t' e (.Send n x) = ok (c, q') := by
    revert hbody; simp only [and_imp]; intros; assumption
  have hne : (∃ err, c = .Refused err) ∨ (∃ err, c = .Gone err) := by
    revert hbody; simp only [and_imp]; intros; assumption
  subst hq
  rw [ends_eq] at hq₀
  exact ⟨pre, hpre', Streams.Pipe.refused_stopped h₀ hq₀ hw hl hn hc hne⟩

/-- One provider read and the exact optional event handed up. -/
structure UpSummary {N : Usize}
    (aR : core.convert.AsRef B (Slice U8))
    (p₀ p' : pipe.Pipe N) (o o' : over.Over pipe.End B)
    (log Δ : List (Side × Op))
    (ev : Option (fictionet_interface_byte_stream.Event B)) : Prop where
  slot : o'.slot = o.slot
  out : o'.out = o.out
  done : o'.done = o.done
  control : o'.control = o.control
  reached : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
    Streams.Pipe.Ends p₀ p' (log ++ Δ)
  side : ∀ x ∈ Δ, x.1 = Streams.Pipe.side o.slot
  data : Streams.Over.DataOf aR (ev.toList.map .fed) (received (atEnd (Streams.Pipe.side o.slot) Δ))
  ended : (∃ e, ev = some (.Ended e)) ↔ (Streams.Pipe.side o.slot, Op.ended) ∈ Δ
  noControl : (atEnd (Streams.Pipe.side o.slot) Δ).filter Streams.Over.isControl = []
  noSend : sent (atEnd (Streams.Pipe.side o.slot) Δ) = []

/-- Read back the provider steps and exposed event of `Over::up`. -/
theorem up_summary {M : Type} {N : Usize} {mk : over.Make M B}
    (hmk : Streams.Over.MakeLaw aR mk)
    {p₀ p p' : pipe.Pipe N} {log : List (Side × Op)}
    (hr : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      Streams.Pipe.Ends p₀ p log)
    {o o' : over.Over pipe.End B} {ev : Option (fictionet_interface_byte_stream.Event B)}
    {m m' : M} {t : fictionet_core.Time}
    (hp : over.Over.up aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk o p m t = ok (ev, o', p', m')) :
    ∃ Δ, UpSummary aR p₀ p' o o' log Δ ev := by
  have hr' : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      (Streams.Over.Ends pipe.Status.Insts.Fictionet_interface_streamsOverEnding) p₀ p log := by
    rw [ends_eq]; exact hr
  obtain ⟨hslot, hout, hrest⟩ := Streams.Over.up_run hmk hr' hp
  obtain ⟨hdone, hcontrol, Δ, hbody⟩ := hrest
  revert hbody
  simp only [and_imp]
  intro hrΔ hΔ hdata hend hctl hsent
  rw [ends_eq] at hrΔ
  exact ⟨Δ, {
    slot := hslot
    out := hout
    done := hdone
    control := hcontrol
    reached := hrΔ
    side := hΔ
    data := hdata
    ended := hend
    noControl := hctl
    noSend := hsent
  }⟩

/-- One provider write run and the commands the closure supplied in order. -/
structure DownSummary {N : Usize} {Q : Type}
    (aR : core.convert.AsRef B (Slice U8))
    (p₀ p' : pipe.Pipe N) (o o' : over.Over pipe.End B)
    (log Δ : List (Side × Op))
    (cm : core.ops.function.FnMut Q Unit (Option (fictionet_interface_byte_stream.Command B)))
    (u u' : Q) (acts : List (Streams.Over.Act B)) (ws' : List (List U8)) : Prop where
  slot : o'.slot = o.slot
  reached : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
    Streams.Pipe.Ends p₀ p' (log ++ Δ)
  side : ∀ x ∈ Δ, x.1 = Streams.Pipe.side o.slot
  gives : Streams.Over.Gives cm u acts u'
  commands : ∀ a ∈ acts, (∃ cmd, a = .gave cmd) ∨ a = .idle
  noReceive : received (atEnd (Streams.Pipe.side o.slot) Δ) = []
  noEnd : (Streams.Pipe.side o.slot, Op.ended) ∉ Δ
  controls : List.Sublist
    ((atEnd (Streams.Pipe.side o.slot) Δ).filter Streams.Over.isControl ++ Streams.Over.heldOp o'.control)
    (Streams.Over.heldOp o.control ++ acts.flatMap Streams.Over.control)
  writes : Streams.Over.WritesOf aR acts ws'
  send : ∀ ws d, Streams.Over.SendInv aR o (sent (atEnd (Streams.Pipe.side o.slot) log)) ws d →
    ∃ d', Streams.Over.SendInv aR o' (sent (atEnd (Streams.Pipe.side o.slot) (log ++ Δ)))
      (ws ++ ws') (d || d') ∧
      (d' = true →
        Streams.Over.Refused (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
          pipe.Status.Insts.Fictionet_interface_streamsOverEnding p₀ o.slot log
          (atEnd (Streams.Pipe.side o.slot) Δ) ∧
        (d = false →
          List.IsPrefix (sent (atEnd (Streams.Pipe.side o.slot) (log ++ Δ))) (ws ++ ws').flatten))

/-- Read back the provider and command closure steps of `Over::down`. -/
theorem down_summary {Q : Type} {N : Usize}
    {cm : core.ops.function.FnMut Q Unit (Option (fictionet_interface_byte_stream.Command B))}
    {p₀ p p' : pipe.Pipe N} {log : List (Side × Op)}
    (hr : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      Streams.Pipe.Ends p₀ p log)
    {o o' : over.Over pipe.End B} {u u' : Q} {t : fictionet_core.Time}
    (hp : over.Over.down aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) cm o p t u = ok (o', p', u')) :
    ∃ Δ acts ws', DownSummary aR p₀ p' o o' log Δ cm u u' acts ws' := by
  have hr' : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      (Streams.Over.Ends pipe.Status.Insts.Fictionet_interface_streamsOverEnding) p₀ p log := by
    rw [ends_eq]; exact hr
  obtain ⟨hslot, Δ, acts, hbody⟩ := Streams.Over.down_run hr' hp
  revert hbody
  simp only [and_imp]
  intro hrΔ hΔ hg hcmd hrv hend hctl hwsEx hsend
  obtain ⟨ws', hws'⟩ := hwsEx
  rw [ends_eq] at hrΔ
  exact ⟨Δ, acts, ws', {
    slot := hslot
    reached := hrΔ
    side := hΔ
    gives := hg
    commands := hcmd
    noReceive := hrv
    noEnd := hend
    controls := hctl
    writes := hws'
    send := fun ws d hinv => hsend ws d hinv ws' hws'
  }⟩

end Http1EngineOverPipe
