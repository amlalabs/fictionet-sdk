import RfcFormTcpUniqProtoRel
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Emit.Retrans.Outstanding
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Timers.Finished.WakeFarFacts
import TcpProtoSpec.SendStream

/-! # Whether the retransmission timer runs does not depend on the agreed settings

Two logs with one tail and the same segments may agree on different settings. The settings only move the time the
timer started at, so both logs say alike whether it runs (`earliestRtoPosition_alike`). -/

open TcpProtoSpec TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerLate

variable {M : Type} {a b : Agreed} {f g : List (Entry M)} {net : Network} {cfg : LocalConfig}

/-- What is outstanding does not depend on the agreed settings. -/
theorem earliestOutstanding_agreed (a b : Agreed) (p : List Event) :
    earliestOutstanding a p = earliestOutstanding b p := by
  obtain ⟨iss, una, nxt, -⟩ := sndState_core_eq a b (.inl rfl : ProtoRel p p)
  simp only [earliestOutstanding, iss, una, nxt]

/-- With nothing outstanding after a send, nothing was before it. -/
theorem idle_before_sent {p : List Event} {x : Tx} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (idle : earliestOutstanding a (p ++ [.sent x]) = none) : earliestOutstanding a p = none := by
  by_contra some_
  obtain ⟨y, out⟩ := Option.ne_none_iff_exists'.mp some_
  have old := TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding out
  have new := TcpLayerTopEmitRetransOutstanding.outstanding_sndStep_sent a _ p x y
    (SendStream.sndFlight_lt_half_of_eventOk events ((Bool.and_eq_true _ _).mp old).1) old
  rw [← ZeroWindow.sndState_append] at new
  obtain ⟨_, still⟩ := TcpLayerTopTimersFinished.earliestOutstanding_of_outstanding a _ y new
  rw [idle] at still; cases still

/-- With nothing outstanding after an entry that is no arrival, nothing was before it. -/
theorem idle_before {p : List Event} {e : Entry M} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (shape : ShapeOk [e]) (received : ∀ x m, e ≠ .received x m)
    (idle : earliestOutstanding a (p ++ proj [e]) = none) : earliestOutstanding a p = none := by
  have silent (same : sndState a (p ++ proj [e]) = sndState a p) : earliestOutstanding a p = none := by
    unfold earliestOutstanding at idle ⊢; exact same ▸ idle
  cases e with
  | sent x m => exact idle_before_sent events idle
  | received x m => exact (received x m rfl).elim
  | wire w =>
    cases w <;> first | exact (shape _ List.mem_cons_self).elim | exact silent (ZeroWindow.sndState_append a p _)
  | user t c =>
    cases c <;> first
      | exact silent (congrArg _ (List.append_nil _)) | exact silent (ZeroWindow.sndState_append a p _)
  | _ => exact silent (congrArg _ (List.append_nil _))

/-- With nothing outstanding, both logs say alike whether a segment that was put off started the timer. -/
theorem deferredRtoOrigin_alike (same : proj f = proj g)
    (front : deferredRtoOrigin a f = deferredRtoOrigin b g) {r : List (Entry M)} (shape : ShapeOk r)
    (events : ∀ pe ∈ withPrefix (proj (f ++ r)), EventOk net cfg a pe)
    (idle : earliestOutstanding a (proj (f ++ r)) = none) :
    (deferredRtoOrigin a (f ++ r)).isSome = (deferredRtoOrigin b (g ++ r)).isSome := by
  induction r using List.reverseRecOn with
  | nil => rw [List.append_nil, List.append_nil, front]
  | append_singleton r e ih =>
    rw [← List.append_assoc, SendStream.proj_append] at events idle
    have before : ∀ pe ∈ withPrefix (proj (f ++ r)), EventOk net cfg a pe := fun pe member =>
      events pe (SendStream.withPrefix_append_mem member)
    have ih := ih (fun e member => shape e (List.mem_append_left _ member)) before
    have here : ShapeOk [e] := fun x member => shape x (List.mem_append_right _ member)
    have segments (t : List (Entry M)) : proj (g ++ t) = proj (f ++ t) := by
      rw [SendStream.proj_append, SendStream.proj_append, same]
    rw [← List.append_assoc, ← List.append_assoc]
    unfold deferredRtoOrigin at ih ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append]
    generalize (prefixes (f ++ r)).foldl _ none = left at ih ⊢
    generalize (prefixes (g ++ r)).foldl _ none = right at ih ⊢
    simp only [List.foldl_cons, List.foldl_nil, List.append_assoc, segments, earliestOutstanding_agreed b a]
    cases e with
    | received x m =>
      cases was : earliestOutstanding a (proj (f ++ r)) with
      | none =>
        have alike := ih was
        simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
        split_ifs <;> simpa using alike
      | some y => simp [← List.append_assoc, SendStream.proj_append (f ++ r), idle]
    | wire w => cases w <;> first | rfl | exact ih (idle_before before here (by simp) idle)
    | lowerDeferred t seq syn =>
      rw [idle_before before here (by simp) idle]
      cases left <;> cases right <;> simp
    | _ => exact ih (idle_before before here (by simp) idle)

/-- Both logs say alike whether the retransmission timer runs. -/
theorem earliestRtoPosition_alike (same : proj f = proj g)
    (front : deferredRtoOrigin a f = deferredRtoOrigin b g) {r : List (Entry M)} (shape : ShapeOk r)
    (events : ∀ pe ∈ withPrefix (proj (f ++ r)), EventOk net cfg a pe) :
    (earliestRtoPosition a (f ++ r)).isSome = (earliestRtoPosition b (g ++ r)).isSome := by
  unfold earliestRtoPosition
  rw [SendStream.proj_append g, ← same, ← SendStream.proj_append, earliestOutstanding_agreed b a]
  cases idle : earliestOutstanding a (proj (f ++ r)) with
  | none => simpa using deferredRtoOrigin_alike same front shape events idle
  | some _ => rfl

end TcpLayerLate
