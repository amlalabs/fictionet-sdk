module
public import Http1Engine.Effect.Http1.StepBelow
public import Http1Engine.Effect.Http1.StepAbove
public import Http1Engine.Effect.OverPipe.OverNew
public import Http1Engine.Effect.OverPipe.StatusEnded
@[expose] public section

/-! # Accessors for `Streams.Over` specifications

Reads `Streams.Over.SendInv`, `Streams.Over.Refused`, and `Streams.Over.poll_run`
by fact type rather than tuple position, keeping external specification unpacking
out of `Effect/`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Machines.Streams

namespace Http1EngineOverPipe

open Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The source of one event `Over` steps its user with. -/
abbrev One (B : Type) := fictionet_interface_streams.over.One
  (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B))

theorem one_next_some (ev : fictionet_interface_byte_stream.Event B) :
    fictionet_interface_streams.over.One.Insts.Fictionet_codecMachineSource.next (some ev : One B) =
      ok (some ev, none) := rfl

theorem one_next_none :
    fictionet_interface_streams.over.One.Insts.Fictionet_codecMachineSource.next (none : One B) =
      ok (none, none) := rfl

theorem one_next_some' (ev : fictionet_interface_byte_stream.Event B) :
    (Streams.Over.one B).next (some ev : One B) = ok (some ev, none) := rfl

theorem one_next_none' : (Streams.Over.one B).next (none : One B) = ok (none, none) := rfl

/-- The clock step leaves the engine's `Room` as it was. -/
theorem time_room (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    rules.Http1.room_below aR aM cB hH kK cC s' = rules.Http1.room_below aR aM cB hH kK cC s :=
  Http1EngineRuns.http1_time_room_below aR aM cB hH kK cC s s' now h

/-- A step from below of an engine whose `Room` said yes takes the single event. -/
theorem step_one_takes (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B)
    (x : Option fictionet_core.Time) (rest : One B)
    (hroom : rules.Http1.room_below aR aM cB hH kK cC u = ok true)
    (hstep : Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC (Streams.Over.one B)
      u now (some ev : One B) = ok (x, u₁, rest)) :
    rest = none :=
  step_below_takes_one aR aM cB hH kK cC (Streams.Over.one B) (some ev) none ev
    (one_next_some ev) one_next_none u u₁ now x rest hroom hstep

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

/-- Named summary of `Streams.Over.poll_run` for an HTTP/1 engine over the pipe. -/
structure PollSummary {N : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (p₀ p' : pipe.Pipe N) (o o' : over.Over pipe.End B)
    (u u' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log Δ : List (Side × Op)) (acts : List (Streams.Over.Act B))
    (ws' : List (List U8)) : Prop where
  slot : o'.slot = o.slot
  reached : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
    Streams.Pipe.Ends p₀ p' (log ++ Δ)
  side : ∀ x ∈ Δ, x.1 = Streams.Pipe.side o.slot
  acts_ok : Streams.Over.Acts
    (Http1.Insts.Fictionet_codecMachineSMUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
    (Http1.Insts.Fictionet_codecMachineRoomUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
    (Http1.Insts.Fictionet_codecMachineSourceDownCommand HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
    u acts u'
  data : Streams.Over.DataOf aR acts (received (atEnd (Streams.Pipe.side o.slot) Δ))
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

/-- Unpack `Streams.Over.poll_run` into `PollSummary`. -/
theorem poll_summary {M : Type} {N : Usize} {mk : over.Make M B}
    (hroom : Streams.Over.RoomLaw
      (Http1.Insts.Fictionet_codecMachineSMUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineRoomUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC))
    (hmk : Streams.Over.MakeLaw aR mk)
    {p₀ p p' : pipe.Pipe N} {log : List (Side × Op)}
    (hr : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      Streams.Pipe.Ends p₀ p log)
    {o o' : over.Over pipe.End B} {u u' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {m m' : M} {t : fictionet_core.Time} {tk : U64}
    (hp : over.Over.poll aR cB
      (Http1.Insts.Fictionet_codecMachineSMUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineRoomUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineSourceDownCommand HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus N)
      (pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError N)
      pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk o u p m t =
        ok (tk, o', u', p', m')) :
    ∃ Δ acts ws', PollSummary aR aM cB hH kK cC p₀ p' o o' u u' log Δ acts ws' := by
  have hr' : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      (Streams.Over.Ends pipe.Status.Insts.Fictionet_interface_streamsOverEnding) p₀ p log := by
    rw [ends_eq]; exact hr
  obtain ⟨hslot, Δ, acts, hbody⟩ := Streams.Over.poll_run hroom hmk hr' hp
  revert hbody
  simp only [and_imp]
  intro hrΔ hΔ hacts hdata _ _ _ _ hwsEx hsend
  obtain ⟨ws', hws'⟩ := hwsEx
  rw [ends_eq] at hrΔ
  exact ⟨Δ, acts, ws', {
    slot := hslot
    reached := hrΔ
    side := hΔ
    acts_ok := hacts
    data := hdata
    writes := hws'
    send := fun ws d hinv => hsend ws d hinv ws' hws'
  }⟩

end Http1EngineOverPipe
