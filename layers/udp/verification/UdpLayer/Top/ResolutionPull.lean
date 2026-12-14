import UdpLayer.Lemmas.Bridge
import UdpLayer.Step.Pull
import RfcFormUdp.ResolutionReading

/-! Extending the UDP call history when a pull delivers a result and
takes the next recorded resolution debt into the result slot. -/

open Machines Machines.Calls UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

open Udp.Host in
theorem pull_refill_kept {facts : Facts}
    {l : List (ResolutionEvent Msg)}
    {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)}
    {before mid after : RunWithResolution} {reason : StackBoundary.SendRefusal} {x : Ab}
    (run : Rfc.Runs (fun q : RunWithResolution =>
      facts.Coherent ∧ q = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) l before)
    (kept : Kept (formWithResolution Msg facts) udpResolutionReading l h)
    (deliver : ResolutionEvent.step (Message := Msg) facts before (.ordinary (.deliverError reason)) mid)
    (refill : ResolutionEvent.step (Message := Msg) facts mid .refill after)
    (read : udpResolutionReading.up (.record x) (.result (.sendError (.passedUp reason)))) :
    Kept (formWithResolution Msg facts) udpResolutionReading
      (l ++ [.ordinary (.deliverError reason), .refill]) (h ++ [.up (.record x)]) := by
  have afterRun := Rfc.Runs.snoc (Rfc.Runs.snoc run deliver) refill
  have advanced : (formWithResolution Msg facts).Allowed
      (l ++ [.ordinary (.deliverError reason), .refill]) :=
    ⟨after, by simpa only [List.append_assoc, List.singleton_append] using afterRun⟩
  refine ⟨advanced, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, kept.below, tookBelow_append, List.nil_append]
    change _ ++ [] = _ ++ []
    rfl
  · rw [List.flatMap_append, kept.above, tookAbove_append, List.nil_append]
    change _ ++ [] = _ ++ []
    rfl
  · change List.Forall₂ udpResolutionReading.up (ups (h ++ [.up (.record x)]))
      ((l ++ [ResolutionEvent.ordinary (.deliverError reason), ResolutionEvent.refill]).flatMap ResolutionEvent.up)
    rw [ups_append, List.flatMap_append]
    exact forall₂_append kept.up (.cons read .nil)
  · change List.Forall₂ udpResolutionReading.down (downs (h ++ [.up (.record x)]))
      ((l ++ [ResolutionEvent.ordinary (.deliverError reason), ResolutionEvent.refill]).flatMap ResolutionEvent.down)
    rw [downs_append, List.flatMap_append]
    exact forall₂_append kept.down .nil

#print axioms pull_refill_kept

end UdpLayerTop
