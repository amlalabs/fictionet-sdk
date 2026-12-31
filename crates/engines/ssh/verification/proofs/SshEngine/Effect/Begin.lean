import SshEngine.Effect.CopyOffer
import SshEngine.Effect.Output

/-! # Fix the offer when the program identifies the server -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)

namespace SshEngine.StrictRun

variable {B W A N M : Type} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B} {s next : engine.Server B W A N M}
  {outs sent : List (types.Msg B N)}

theorem identify (h : Output s outs sent) {now}
    (call : step.Server.take_above buf w a s now .Identify = ok (.Ok (), next)) :
    Output next outs sent ∧ ∃ offer,
      identifiedOffer w s none .Identify (.Ok ()) = some offer ∧
      next = {s with identification_sent := true, first_offer := some offer, now := next.now, output := next.output} := by
  rw [step.Server.take_above] at call
  obtain ⟨room, -, call⟩ := bind_ok_inv call
  cases room with
  | false => simp at call
  | true =>
    obtain ⟨⟨d, t⟩, act, call⟩ := bind_ok_inv call
    cases d with
    | Refused | Disabled => simp at call
    | Accepted =>
      rw [step.Server.command] at act
      obtain ⟨offer, props⟩ := identified buf w a s t act
      obtain ⟨v, added, push⟩ := props.pushed
      obtain ⟨time, -, done⟩ := bind_ok_inv call
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      rw [props.state]
      refine ⟨h.control rfl push rfl, offer, ?_, rfl⟩
      rw [identifiedOffer, props.chosen]
      rfl

/-- The random cookie can change. The algorithms that control strict
sending are the same in the transcript and the negotiation copy. -/
structure Started (s next : engine.Server B W A N M) (read : B → Slice U8)
    (offer msg : types.KexInit B) (x : engine.Exchange B N M) : Prop where
  sentLists : algorithms read msg = algorithms read offer
  keptLists : algorithms read x.own = algorithms read offer
  fresh : x.own_sent = false
  noPeer : x.peer = none
  noSkip : x.skip_next = false
  noKeys : x.material = none
  noReply : x.reply_sent = false
  pending : x.pending_dh = none
  notSent : x.sent_newkeys = false
  queue : ∃ added, ring.Ring.push s.transport_ready (.Kexinit msg) =
    ok (added, next.transport_ready)
  state : next = {s with first_offer := none, exchange := some x, random_index := next.random_index, transport_ready := next.transport_ready}

theorem begin_first (read : B → Slice U8)
    (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)
    {offer : types.KexInit B} (saved : s.first_offer = some offer)
    (call : engine.Server.begin_exchange buf w a s = ok next) :
    ∃ msg x, Started s next read offer msg x := by
  rw [engine.Server.begin_exchange] at call
  obtain ⟨⟨msg, t⟩, fresh, call⟩ := bind_ok_inv call
  obtain ⟨same, rfl⟩ := first_lists buf w a s offer msg t saved fresh
  obtain ⟨kept, clone, call⟩ := bind_ok_inv call
  iterate 2 obtain ⟨_, -, call⟩ := bind_ok_inv call
  obtain ⟨⟨added, q⟩, push, done⟩ := bind_ok_inv call
  cases Result.ok.injEq.mp done
  have lists : algorithms read msg = algorithms read offer := by rw [algorithms, algorithms, same]
  exact ⟨msg, _, {
    sentLists := lists, keptLists := (copied_offer buf read copies clone).trans lists
    fresh := rfl, noPeer := rfl, noSkip := rfl, noKeys := rfl, noReply := rfl
    pending := rfl, notSent := rfl, queue := ⟨added, push⟩, state := rfl }⟩

end SshEngine.StrictRun
