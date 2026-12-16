import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapTable
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState

/-! # The entries of lane 157 across the permission and its end

`PublicSourceHistory` has no entry for a datagram queued from 0.0.0.0 under a
permission. Its wildcard and named entries are untouched by
`permit_ipv4_bootstrap` and `end_ipv4_bootstrap`: each stays the same native entry, with
its octets, its index, its check and its row's lookup. This does not say that the whole
history describes the returned sockets: the model's list of permitted ports changes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The native entry of a wildcard or a named source was not queued under a
permission. -/
theorem PublicSourceEntry.Match.not_bootstrap {e : PublicSourceEntry} {pay : List U8} {m : Meta} {c : Cfg}
    {chosen : Usize} {err : Option fictionet_interface_datagrams.SendRefusal} (phase : e.QueuedPhase c chosen err)
    (match_ : e.Match pay m) : ¬ IsBootstrapMeta m := by
  rintro ⟨_, _, _, _, _, entry, two⟩
  cases e with
  | wildcard t =>
    obtain ⟨check, checked, is_⟩ := match_
    have e' := is_.entryEq
    rw [entry] at e'
    injection e' with _ e'
    subst e'
    cases p : t.phase <;> rw [p] at checked <;> simp only [ColdWildcardPhase.queuedCheck] at checked <;>
      rcases two with rfl | rfl <;> cases checked
  | named t =>
    have is_ : ExplicitUdpEntry t.occ t.check pay m := match_
    have e' := is_.entryEq
    rw [entry] at e'
    injection e' with _ e'
    have named : NamedCheck t.check := ExplicitUdpTracked.QueuedPhase.named phase
    rcases named with n | n | n <;> rcases two with z | z <;> rw [← e', z] at n <;> cases n

/-- Each entry of the history across rows whose entries were only rewritten by
`revokeMeta`. -/
theorem PublicSourceHistory.OnRows.entry_rechecked {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory} {before after : Sockets} {f : Meta → Meta}
    (initial : history.OnRows udp c₀ facts₀ n before)
    (kept : UdpRowsRechecked udp.fictionet_layer_udpmemoryMemoryInst f before.udp.udp.rows after.udp.udp.rows)
    (other : ∀ m, ¬ IsBootstrapMeta m → f m = m) {e : PublicSourceEntry} (here : e ∈ history.entries) :
    ∃ old new es met met' m, ∃ pay : Slice U8,
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row before.udp.udp.rows e.slot =
        ok (some old) ∧
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row after.udp.udp.rows e.slot =
        ok (some new) ∧
      new.wait_v6 = old.wait_v6 ∧ UdpTxView udp.fictionet_layer_udpmemoryMemoryInst old.tx es met pay ∧
      UdpTxView udp.fictionet_layer_udpmemoryMemoryInst new.tx (es.map f) met' pay ∧
      es[e.pos]? = some m ∧ (es.map f)[e.pos]? = some m ∧ e.Match pay.val m := by
  obtain ⟨_, q, tagged, st⟩ := initial
  obtain ⟨inside, old, read⟩ := st.body.present e here
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo e.slot old inside read).tx
  obtain ⟨m, at_, match_⟩ := queue.tracked e here rfl
  obtain ⟨new, now, same_, views⟩ := kept.row e.slot old read
  obtain ⟨met', view'⟩ := views es met pay queue.view
  refine ⟨old, new, es, met, met', m, pay, read, now, by rw [same_], queue.view, view', at_, ?_, match_⟩
  rw [List.getElem?_map, at_]
  exact congrArg some (other m (match_.not_bootstrap (st.body.queuedPhase e here)))

end StackGlue.Poll
