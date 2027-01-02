import TcpLayer.Top.Form.OwedAtOpening
import TcpLayer.Inv.TopInv.SynLeads

/-! # What a SYN passes in the queue of replies -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Message : Type} {es : List (CallsEv Message)} {W W' : QueuedReply → Prop} {done : List (CallsEv Message)}
  {e : CallsEv Message}

/-- When a connection sends a SYN or a SYN,ACK after the log `done`, `W` holds of what is left of each reply between its two
sockets that was owed when it opened.
When a reply leaves, `W` holds of each that was queued before all those on its way. -/
def SynPasses (W : QueuedReply → Prop) (done : List (CallsEv Message)) : CallsEv Message → Prop
  | .host (.conn nm ⟨ends, _, .entry (.sent tx _)⟩) => tx.seg.header.flags.syn = true →
      ∃ pair old, ends = some pair ∧ OwedAtOpening done nm pair old ∧ ∀ reply ∈ old, reply.pair = pair → W reply
  | .sendReply _ a diffserv _ _ => ∀ owed before after, owedState done = some owed → owed.replies = before ++ after →
      (∀ earlier ∈ before, earlier.way ≠ (a.destination, a.source, diffserv)) → ∀ earlier ∈ before, W earlier
  | _ => True

theorem SynPasses.imp (passes : SynPasses W done e)
    (weaker : ∀ owed, owedState done = some owed → ∀ reply ∈ owed.replies, W reply → W' reply) : SynPasses W' done e := by
  unfold SynPasses at passes ⊢
  split
  · intro syn
    obtain ⟨pair, old, its, opened, waits⟩ := passes syn
    obtain ⟨_, _, state, queue⟩ := opened.queued
    exact ⟨pair, old, its, opened, fun reply inside goes =>
      weaker _ state _ (queue ▸ List.mem_append_left _ inside) (waits reply inside goes)⟩
  · exact fun _ _ _ state split others earlier inside =>
      weaker _ state _ (split ▸ List.mem_append_left _ inside) (passes _ _ _ state split others earlier inside)
  · trivial

theorem SynPasses.of_noSyn {log : List (CallsEv Message) → List (CallsEv Message)} (none_ : NoSyn es = true := by rfl) :
    EachAt (fun done => SynPasses W (log done)) es :=
  .quiet fun e member done => by
    have here := List.all_eq_true.mp none_ e member
    unfold SynPasses
    split
    · exact fun syn => by simp [syn] at here
    · cases here
    · trivial

end TcpLayerTopInv
