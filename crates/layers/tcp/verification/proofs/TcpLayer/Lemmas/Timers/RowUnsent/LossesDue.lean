import TcpLayer.Inv.TopInv.TcpTopRel

/-! # What a lost segment was refused for

IP can get a route or a source address at any time, so TCP puts a segment refused for want of one off. `LossesDue`: no
segment that the log has as sent and lost was refused for that. One lost for its size fits the limit that the refusal names,
unless that is one no device of TCP's has: under 28 octets of text and the header. A lost SYN is short. Only a step that takes a refusal from IP has to show it
(`LossesDue.of_crossed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersRowUnsentCond

/-- A SYN has no text, and at most 20 octets of options. -/
def ShortSyn (tx : Tx) : Prop := tx.seg.isSyn = true → tx.bytes.length ≤ 40

/-- What each segment is that TCP makes: it probes for no longer path. -/
structure PlainTx (tx : Tx) : Prop where
  short : ShortSyn tx
  probes : tx.pathProbeLimit = none

/-- What holds of a segment that the event logs as sent and lost. -/
def LossDue : CallsEv Msg → Prop
  | .unsentSeg _ _ tx _ why true => why ∉ [.refused .noRoute, .refused .arguments, .refused .tooLarge] ∧
      (∀ limit, why = .tooLarge limit → limit < 48 ∨ tx.bytes.length ≤ limit) ∧ PlainTx tx
  | .pathLimited _ _ _ limit tx _ true => tx.bytes.length ≤ limit ∧ PlainTx tx
  | _ => True

/-- What holds of every segment that the log has as sent and lost. -/
def LossesDue (log : List (CallsEv Msg)) : Prop := ∀ e ∈ log, LossDue e

variable {log es : List (CallsEv Msg)}

theorem LossesDue.append (before : LossesDue log) (added : LossesDue es) : LossesDue (log ++ es) :=
  fun e here => (List.mem_append.mp here).elim (before e) (added e)

/-- What TCP takes as the answer to a refused SEND came from a refusal. -/
private theorem refusal_of_took {done crossed : List LayerEv} {why : IpRefusal}
    (took : why.below ∈ tookBelow tcpReading done crossed) : ∃ f, .unsent f ∈ crossed := by
  induction crossed generalizing done with
  | nil => cases took
  | cons e rest ih =>
    rcases List.mem_append.mp took with now | later
    · cases e with
      | unsent f => exact ⟨f, List.mem_cons_self⟩
      | below b => rcases b with (_ | _ | _) | _ <;> cases why <;> cases List.mem_singleton.mp now
      | deferred => cases now
      | failed | waiting => cases why <;> cases List.mem_singleton.mp now
      | _ => cases now
    · exact (ih later).imp fun _ => List.mem_cons_of_mem _

/-- The steps of a call that takes no refusal lose no segment. -/
theorem LossesDue.of_crossed {r : Machines.Rfc (CallsEv Msg) (CallsBelow Msg) HostForm.Up HostForm.Above HostForm.Down}
    (reads : r.below = CallsEv.below) {h crossed : List LayerEv} (before : Kept r tcpReading log h)
    (after : Kept r tcpReading (log ++ es) (h ++ crossed)) (none_ : ∀ f, .unsent f ∉ crossed) : LossesDue es := by
  intro e here
  have took := after.below
  rw [List.flatMap_append, tookBelow_append, before.below, List.append_cancel_left_eq, reads] at took
  have quiet (why : IpRefusal) : why.below ∉ e.below := fun is =>
    let ⟨f, crossed⟩ := refusal_of_took (took ▸ List.mem_flatMap.mpr ⟨_, here, is⟩)
    none_ f crossed
  cases e with
  | unsentSeg _ _ _ _ why => exact (quiet why (List.mem_singleton_self _)).elim
  | pathLimited _ _ _ limit => exact (quiet (.tooLarge limit) (List.mem_singleton_self _)).elim
  | _ => trivial

end TcpLayerTopTimersRowUnsentCond
