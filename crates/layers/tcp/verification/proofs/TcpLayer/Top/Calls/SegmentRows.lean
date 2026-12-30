import TcpLayer.Lemmas.Timers.Row.Emit.PrepareRowOrigin
import TcpLayer.Top.Join.DeferredRow
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.ResolutionMeets

/-! # The row that a segment goes from

When a segment goes to the layer below or is refused there, only the row that `prepare` chose changes its send side, and
no row gets CLOSED (`SegmentStep`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s₀ s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}

/-- What a segment that goes, or is refused, makes of the row `i`: the send side changes only in the row that `prepare`
chose, a row that is CLOSED, or listens or dials, did so before, and the number stays. -/
structure SegmentStep (s : Tcp M Bf Rn Rw Ow) (i : Usize) (old row : conn.Conn Bf Rn) : Prop where
  still : row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen ∨ row.incarnation.state = .SynSent →
    old.incarnation.state = row.incarnation.state
  sent : row.incarnation.send = old.incarnation.send ∨ s.prepared = .Row i
  number : TcpEffect.numbering row = TcpEffect.numbering old

theorem SegmentStep.closed {i : Usize} {old row : conn.Conn Bf Rn} (step : SegmentStep s i old row)
    (closed : row.incarnation.state = .Closed) : old.incarnation.state = .Closed := (step.still (.inl closed)).trans closed

private theorem SegmentStep.refl (i : Usize) (row : conn.Conn Bf Rn) : SegmentStep s i row row := ⟨fun _ => rfl, .inl rfl, rfl⟩

private theorem SegmentStep.of_sent {iR iM eR eM} {i : Usize} {old row : conn.Conn Bf Rn} {built time} (chosen : s.prepared = .Row i)
    (sent : output.Conn.sent iR iM eR eM old built time = ok row) : SegmentStep s i old row := by
  obtain ⟨kept, states, -⟩ := TcpLayerSentFrame.sent_keeps_holder sent
  refine ⟨fun early => ?_, .inr chosen, (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj kept).2).2).2).2⟩
  rcases states with same | ⟨_, is⟩ | ⟨_, is⟩ | ⟨_, is⟩
  · exact same.symm
  all_goals simp [is] at early

/-- The segment that `prepare` chose goes. -/
theorem SegmentStep.of_emit (base : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s)) {out out' : Slice U8}
    (len : out.length = hd.len.val) (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out')) :
    RowsRel mem (SegmentStep s) s s' :=
  (RowsRel.of_emit_sent base.toRel prep len run).mono fun _ _ _ step => by
    rcases step with rfl | ⟨chosen, _, sent⟩
    · exact .refl _ _
    · have step := SegmentStep.of_sent chosen sent
      exact ⟨step.still, .inr chosen, step.number⟩

/-- The layer below puts off the segment that `prepare` chose. -/
private theorem SegmentStep.of_deferred (laws : TcpStorageLaws mem)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s') : RowsRel mem (SegmentStep s) s s' :=
  (RowsRel.of_deferred laws run).mono fun _ old _ step => by
    rcases step with rfl | ⟨chosen, armed, arm, rfl⟩
    · exact .refl _ _
    · rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨_, rfl⟩ <;> exact ⟨fun _ => rfl, .inr chosen, rfl⟩

/-- The layer below refuses the segment that `prepare` chose. -/
theorem SegmentStep.of_unsent (base : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₀ l h)
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    {why : fictionet_interface_datagrams.SendRefusal} (run : (tcpTakes mem).LayerInst.unsent s now why = ok s') :
    RowsRel mem (SegmentStep s) s s' := by
  by_cases off : TcpEffect.PutsOff s why
  · exact SegmentStep.of_deferred laws ((TcpEffect.Tcp.layer_unsent_puts_off off).symm.trans run)
  obtain ⟨_, _, _, again, chose⟩ := tcp_prepare_keeps now base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prep.symm.trans again)
  refine (RowsRel.of_unsent_sent off base.toRel prep chose.toRel run).mono fun _ _ _ step => ?_
  rcases step with rfl | ⟨_, limited⟩ | ⟨chosen, _, _, sent, rfl⟩
  · exact .refl _ _
  · obtain ⟨_, _, _, _, rfl, _⟩ := TcpLayerTopTimersBurst.segment_limit_written limited
    exact ⟨fun _ => rfl, .inl rfl, rfl⟩
  · have step := SegmentStep.of_sent chosen sent
    exact ⟨fun early => step.still early, .inr chosen, step.number⟩

#print axioms SegmentStep.of_unsent

end TcpTop
