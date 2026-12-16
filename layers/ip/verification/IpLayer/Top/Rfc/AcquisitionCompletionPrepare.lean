import IpLayer.Top.Rfc.AcquisitionCompletionSteps

/-! Native prepare and continuation receipts after extending the IP answer history. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ipRelWithCompletion_prepare
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {l : List Whole.Ev} {h : List IpEvWithCompletion}
    (configured : HostsOf hosts c₀ e4 g4 g6) (now : U64)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct s l h) :
    let m := ipCompletionNativeLayer mem
    let r := ipRfcWithCompletion hosts ipChoices
    let Rel := IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ ipMaxPacketLen ∧ hd.len.val = hd.requested.bytes.val ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          DeferredThen r ipReadingWithCompletion Rel s'' (l ++ es) es' h hd.requested now ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  obtain ⟨o, prepared, events, ran, reached, atTime, present, quiet⟩ :=
    ip_meets_rfc_prepare mem hosts c₀ e4 g4 g6 configured now live.1
  have prior : IpRelHosts mem hosts c₀ e4 g4 g6 ct prepared (l ++ events)
      (h.filterMap forgetIpUnitEvent ++ []) := by simpa using reached
  have extended : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct prepared (l ++ events) h := by
    simpa using ipRelWithCompletion_replay live prior (by simp [tookAbove])
  refine ⟨o, prepared, events, ran, extended, ?_, ?_, ?_⟩
  · rw [ipRfcWithCompletion_clock]
    exact atTime
  · intro hd isSome
    obtain ⟨bound, bytes, onTime, emit, unsent, deferred⟩ := present hd isSome
    refine ⟨bound, bytes, ?_, ?_, ?_, ?_⟩
    · rw [ipRfcWithCompletion_clock]
      exact onTime
    · intro out length
      obtain ⟨sent, out', extra, ranEmit, written, readback, atEmit, onEmit⟩ := emit out length
      have sentRelated := ipRelWithCompletion_replay extended readback (by simp [tookAbove])
      refine ⟨sent, out', extra, ranEmit, written, sentRelated, ?_, ?_⟩
      · rw [ipRfcWithCompletion_clock]
        exact atEmit
      · rw [ipRfcWithCompletion_clock]
        exact onEmit
    · intro reason
      obtain ⟨next, extra, ranUnsent, readback, atUnsent, onUnsent⟩ := unsent reason
      have unsentRelated := ipRelWithCompletion_replay extended readback (by simp [tookAbove])
      refine ⟨next, extra, ranUnsent, unsentRelated, ?_, ?_⟩
      · rw [ipRfcWithCompletion_clock]
        exact atUnsent
      · rw [ipRfcWithCompletion_clock]
        exact onUnsent
    · obtain ⟨next, extra, ranDeferred, ⟨readback, waits⟩, atDeferred, onDeferred⟩ := deferred
      have deferredRelated := ipRelWithCompletion_replay extended readback (by simp [tookAbove])
      refine ⟨next, extra, ranDeferred, ⟨deferredRelated, ?_⟩, ?_, ?_⟩
      · rcases waits with clear | ⟨d, singleton, defers, atClock, asks⟩
        · exact Or.inl clear
        · refine Or.inr ⟨d, singleton, defers, ?_, asks⟩
          rw [ipRfcWithCompletion_clock]
          exact atClock
      · rw [ipRfcWithCompletion_clock]
        exact atDeferred
      · rw [ipRfcWithCompletion_clock]
        exact onDeferred
  · intro isNone
    obtain ⟨dueTime, afterPull⟩ := quiet isNone
    constructor
    · rw [ipRfcWithCompletion_clock]
      exact dueTime
    · intro pullsNothing
      obtain ⟨due, finished⟩ := afterPull pullsNothing
      constructor
      · intro w wakes ahead
        rw [ipRfcWithCompletion_clock] at ahead ⊢
        exact due w wakes ahead
      · intro w wakes forever recover
        rw [ipRfcWithCompletion_latest] at recover
        exact finished w wakes forever recover

end IpLayerTop
