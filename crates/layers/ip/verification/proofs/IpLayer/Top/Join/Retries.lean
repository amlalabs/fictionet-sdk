import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Effect.Ip.Deferred
import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.Queue.SlotPush
import LayerJoin.ChainOutput

/-! # IP's retry calls keep its relation (`JoinCalls` with IP above)

A join over IP makes two extra calls of IP while IP's output waits on the
layer below (`crates/layers/ip/src/lib.rs`):

* `deferred_for(now, retry)` is `deferred(now)`, then, when a message is
  owed, `retry := Some((front.next_hop, retry))`;
* `lower_progress` calls `unblocked` when the retry waits on the layer
  below, and does nothing otherwise.

Neither changes anything IP's relation reads but `deferred_at` and `retry`
(`IpRelHosts.with_retry`), so each keeps it. With the lower layer's
`want_retry` law, IP meets core's `JoinCalls` for its relation. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Deferring IP changes only the deferral time and the retry. -/
theorem deferred_shape {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred mem s now =
      ok next) :
    next = { s with deferred_at := next.deferred_at, retry := next.retry } := by
  obtain ⟨_, put, -⟩ := IpEffect.ip_deferred_effect mem s now
  cases Library.ok_inj (run.symm.trans put)
  rfl

/-- `deferred_for` leaves the state `deferred` leaves, but for the retry. -/
theorem deferred_for_state {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {u done : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {retry : fictionet_core.layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem u now
      retry = ok done) :
    ∃ u' held, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred mem u now = ok u' ∧
      done = { u' with retry := held } := by
  obtain ⟨u', _, put, -, held⟩ := IpEffect.ip_deferred_for_effect run
  exact ⟨u', _, put, held⟩

/-- Deferring IP for a retry changes only the deferral time and the retry. -/
theorem deferred_for_shape {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {retry : fictionet_core.layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem s now
      retry = ok next) :
    next = { s with deferred_at := next.deferred_at, retry := next.retry } := by
  obtain ⟨u, held, put, same⟩ := deferred_for_state run
  rw [same]
  have shape := congrArg (fun state : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 =>
    { state with retry := held }) (deferred_shape put)
  exact shape

/-- Unblocking IP changes only the deferral time and the retry. -/
theorem unblocked_shape {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem s =
      ok next) :
    next = { s with deferred_at := next.deferred_at, retry := next.retry } := by
  cases Library.ok_inj (run.symm.trans (IpEffect.ip_unblocked_effect mem s))
  rfl

/-- Unblocking IP always returns a state. -/
theorem unblocked_returns (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ next, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem s =
      ok next :=
  ⟨_, IpEffect.ip_unblocked_effect mem s⟩

/-- **`deferred_for` keeps IP's relation.** After `deferred` at `now` took
`u` to `u'`, and `u'` is related to `l` and `h`, `deferred_for` at `now`
with any retry answers a state related to the same log and history. -/
theorem ipRelHosts_deferred_for
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {u u' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {now : U64}
    (d : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred mem u now = ok u')
    (r : IpRelHosts mem H c₀ e4 g4 g6 ct u' l h) (retry : fictionet_core.layer.Retry) :
    ∃ v, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem u now
        retry = ok v ∧ IpRelHosts mem H c₀ e4 g4 g6 ct v l h := by
  obtain ⟨c, e6, hc, q, rq⟩ := r
  obtain ⟨o, ho, -, -⟩ := IpLayerQueue.front_spec mem u'.host.icmp q.owed rq.inv.owed
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
  rw [d, bind_ok, ho, bind_ok]
  cases o with
  | none => exact ⟨u', rfl, c, e6, hc, q, rq⟩
  | some unit =>
    exact ⟨_, rfl,
      (show IpRelHosts mem H c₀ e4 g4 g6 ct u' l h from ⟨c, e6, hc, q, rq⟩).with_retry
        u'.deferred_at (some (unit.requested.next_hop, retry))⟩

/-- Notifying IP of lower-layer progress always returns a state. -/
theorem lower_progress_returns (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ next, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s = ok next := by
  rcases IpEffect.ip_lower_progress_effect mem s with ran | ran <;> exact ⟨_, ran⟩

/-- **`lower_progress` keeps IP's relation**, to the same log and history. -/
theorem ipRelHosts_lower_progress
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {u : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (r : IpRelHosts mem H c₀ e4 g4 g6 ct u l h) :
    ∃ v, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem u =
        ok v ∧ IpRelHosts mem H c₀ e4 g4 g6 ct v l h := by
  rcases IpEffect.ip_lower_progress_effect mem u with kept | cleared
  · exact ⟨u, kept, r⟩
  · exact ⟨_, cleared, r.with_retry _ _⟩

/-- **IP's retry calls in a join (`JoinCalls`)**, for IP's relation, over any
lower layer whose `want_retry` makes `want`'s change (the link's:
`StackHeadlineJoin.link_want_retry`). -/
theorem ip_joinCalls {L Rd : Type}
    {lower : fictionet_core.layer.Layer L (fictionet_interface_packets.Frame U32) Rd
      fictionet_interface_datagrams.SendRefusal}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) (ct : Whole.State → Prop)
    (want : ∀ {l l' : L} {now : U64} {q : fictionet_interface_packets.Frame U32} {w : U64},
      lower.want l now q = ok l' → lower.wake l' = ok w → ∃ r, lower.want_retry l now q = ok (r, l')) :
    Machines.Calls.JoinCalls lower
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem).LayerInst
      (fun u h => ∃ l, IpRelHosts mem H c₀ e4 g4 g6 ct u l h) where
  want := want
  defer := by
    intro u u' h now d ⟨l, r⟩ retry
    obtain ⟨v, e, r'⟩ := ipRelHosts_deferred_for d r retry
    exact ⟨v, e, l, r'⟩
  progress := by
    intro u h ⟨l, r⟩
    obtain ⟨v, e, r'⟩ := ipRelHosts_lower_progress r
    exact ⟨v, e, l, r'⟩

#print axioms ipRelHosts_deferred_for
#print axioms ipRelHosts_lower_progress
#print axioms ip_joinCalls

end IpLayerTop
