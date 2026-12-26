import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Accept.NoPermit
import StackProofs.Top.Accept.UdpNamesCall
import StackProofs.Top.Glue.PollNetTraceBootstrapHolding
import StackProofs.Top.Glue.PollNetTraceBootstrapPermissionTable
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPhase

/-! # No call makes a queued datagram from 0.0.0.0 one that may go

A datagram queued under the permission to send from 0.0.0.0 goes only while its check is the one it
was queued with and a row holds the permission on its port (`UdpGoes`). A row that holds the
permission after a call held it before, but for the row a new permission was given to, and that
call revokes what was queued on the port (`holds_back`; the other way round, `holds_forth`). So a datagram that may
not go before a call may not go
after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

open StackAccept (asksEnd asksPermission noEnd_of_saw noPermit_of_saw shownBy udpNames)

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- The queued datagrams from 0.0.0.0 of a reached state are those of its native table. -/
theorem PublicReached.bootstrapTable (reached : PublicReached p before m) :
    BootstrapUdpTable p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpRows before.sockets.udp.udp
      (publicBootstraps m.udp.entries) := by
  obtain ⟨_, _, st, _⟩ := reached.udp.aligned
  exact (st.bootstrap_table p.storage.udpLayer).1

/-- A holder's port is not zero. -/
theorem PublicReached.held_port (reached : PublicReached p before m) {port : U16} {i : Usize}
    (holds : PublicHolds p before.sockets port i) : port ≠ 0#u16 := by
  obtain ⟨row, read, port_, boot⟩ := holds
  rw [← port_]; exact (reached.bootstrapTable.holder i row read boot).1

/-- Where the row of a holder has the address and port it had, and some row held the permission on the port
before, it is the same row. -/
private theorem PublicReached.same_holder (reached : PublicReached p before m) {port : U16} {i : Usize}
    (holds : PublicHolds p after.sockets port i) (bound : port ≠ 0#u16) (same_ : udpNames after i = udpNames before i)
    (was : ∃ j, PublicHolds p before.sockets port j) : PublicHolds p before.sockets port i := by
  obtain ⟨j, held⟩ := was
  obtain ⟨row, read, port_, boot⟩ := id held
  obtain ⟨holder, now, port', _⟩ := holds
  by_cases here : i = j
  · rw [here]; exact held
  obtain ⟨o, _, was, _⟩ := p.storage.udpLayer.rows.1 before.sockets.udp.udp.rows i
  have ports := (udpNameAt_of now).symm.trans (same_.trans (udpNameAt_of was))
  cases o with
  | none => exact (bound (port'.symm.trans (Prod.mk.inj (Library.ok_inj ports)).2)).elim
  | some old =>
    exact (reached.bootstrapTable.alone j i row old read boot was here
      ((Prod.mk.inj (Library.ok_inj ports)).2.symm.trans (port'.trans port_.symm))).elim

/-- **A call that gives no permission leaves no new holder**: a row that holds it after held it before. -/
theorem PublicCall.Valid.holds_back {call : PublicCall p before after} (valid : call.Valid p m next seen)
    (saw : call.Saw m next seen) (reached : PublicReached p before m) (there : PublicReached p after next)
    (no : asksPermission (shownBy call) = false) {port : U16} {i : Usize} (holds : PublicHolds p after.sockets port i) :
    PublicHolds p before.sockets port i := by
  have was := reached.held_before there valid.follows (noPermit_of_saw no saw) holds
  have bound := there.held_port holds
  have names := StackAccept.PublicCall.udp_names reached call
  cases call with
  | bindUdp _ _ _ _ _ ran =>
    -- The holder before keeps its port, and no other row has the port of a holder.
    obtain ⟨j, held⟩ := was
    obtain ⟨row, read, port_, _⟩ := id held
    obtain ⟨new, now, steady⟩ := (public_bind_steady ran).some_ j row read
    obtain ⟨holder, at_, port', boot⟩ := holds
    by_cases here : j = i
    · rw [← here]; exact held
    · exact (there.bootstrapTable.alone i j holder new at_ boot now here
        ((steady.bound (by rw [port_]; exact bound)).1.trans (port_.trans port'.symm))).elim
  | closeUdp _ _ answer | removeUdp _ _ answer =>
    cases answer with
    | Err _ => exact reached.same_holder holds bound (congrFun names i) was
    | Ok _ =>
      obtain ⟨slot, _, names⟩ := names
      refine reached.same_holder holds bound ((congrFun names i).trans (Function.update_of_ne ?_ ..)) was
      rintro rfl
      obtain ⟨_, now, port_, _⟩ := holds
      have closed := (udpNameAt_of now).symm.trans ((congrFun names i).trans (Function.update_self ..))
      exact bound (port_.symm.trans (Prod.mk.inj (Library.ok_inj closed)).2)
  | _ => exact reached.same_holder holds bound (congrFun names i) was

/-- **A call that ends no permission leaves every holder**: a row that holds it before holds it after. -/
theorem PublicCall.Valid.holds_forth {call : PublicCall p before after} (valid : call.Valid p m next seen)
    (saw : call.Saw m next seen) (reached : PublicReached p before m) (there : PublicReached p after next)
    (no : asksEnd (shownBy call) = false) {port : U16} {i : Usize} (holds : PublicHolds p before.sockets port i) :
    PublicHolds p after.sockets port i := by
  have now := reached.held_after there valid.follows (noEnd_of_saw no saw) holds
  have bound := reached.held_port holds
  have names := StackAccept.PublicCall.udp_names reached call
  cases call with
  | bindUdp _ _ _ _ _ ran =>
    -- A row with a port keeps it and its address.
    obtain ⟨row, read, port_, _⟩ := id holds
    obtain ⟨new, at_, steady⟩ := (public_bind_steady ran).some_ i row read
    obtain ⟨ports, addresses, -⟩ := steady.bound (port_ ▸ bound)
    refine there.same_holder holds bound ((udpNameAt_of read).trans (.trans ?_ (udpNameAt_of at_).symm)) now
    simp [ports, addresses]
  | closeUdp | removeUdp | endBootstrap => cases no
  | _ => exact there.same_holder holds bound (congrFun names i).symm now

/-- A new permission revokes what waits on its port, so a datagram that may go after the call has a holder
that held the permission before. -/
theorem PublicReached.permit_back {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} {told : p.Sockets}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, told))
    (reached : PublicReached p before m) (there : PublicReached p (before.withSockets told) next)
    {t : BootstrapUdpTracked} (here : t ∈ publicBootstraps next.udp.entries) (check : t.check = .Unspecified)
    {i : Usize} (holds : PublicHolds p told t.occ.srcPort i) :
    PublicHolds p before.sockets t.occ.srcPort i := by
  obtain ⟨new, now, port, boot⟩ := holds
  have now : (udpRowsOf p.udp).row told.udp.udp.rows i = ok (some new) := now
  cases socketSet_permit_ipv4_bootstrap_call p.storage.udpLayer.rows ran with
  | invalidHandle | refused => exact ⟨new, now, port, boot⟩
  | again _ _ _ rows => exact ⟨new, (rows.rows i).symm.trans now, port, boot⟩
  | @fresh _ slot _ row _ _ _ may _ count revoke rows =>
    obtain ⟨kept, boots⟩ := udpRowsRechecked_of_fresh p.storage.udpLayer count revoke rows
    have laws := p.storage.udpLayer.rows
    obtain ⟨old, was, is_, _⟩ := kept.back laws now
    have port_ : old.port = t.occ.srcPort := by rw [← port, is_]
    by_cases at_ : i = slot
    · -- What waits on the port of the new permission is revoked.
      subst at_
      obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans was))
      have table := there.bootstrapTable
      obtain ⟨own, readOwn⟩ := table.present t here
      obtain ⟨es, met, pay, view⟩ := table.views _ own readOwn
      obtain ⟨k, at_, entry⟩ := table.tracked t here own es met pay readOwn view
      obtain ⟨first, wasOwn, _, views⟩ := kept.back laws readOwn
      obtain ⟨es₀, met₀, pay₀, view₀⟩ := reached.bootstrapTable.views _ first wasOwn
      obtain ⟨_, view'⟩ := views es₀ met₀ pay₀ view₀
      obtain ⟨rfl, _, _⟩ := view_det view view'
      rw [List.getElem?_map] at at_
      obtain ⟨k₀, _, rfl⟩ := Option.map_eq_some_iff.mp at_
      have is_ := entry.entryEq
      rw [check, ← port_] at is_
      unfold revokeMeta at is_
      split at is_
      · split at is_
        · cases is_
        · rename_i apart; rename_i form
          rw [form] at is_
          exact (apart (Entry.Outbound.inj is_).1).elim
      · rename_i other
        exact (other _ _ _ _ is_).elim
    · refine ⟨old, was, port_, ?_⟩
      rw [← boot, boots i old new was now, ite_eq_right at_]

/-- **A datagram that may go after a call had its holder before it.** -/
theorem PublicCall.Valid.bootstrap_back {call : PublicCall p before after} (valid : call.Valid p m next seen)
    (saw : call.Saw m next seen) (reached : PublicReached p before m)
    (there : PublicReached p after next) {t : BootstrapUdpTracked}
    (here : t ∈ publicBootstraps next.udp.entries) (check : t.check = .Unspecified) {i : Usize}
    (holds : PublicHolds p after.sockets t.occ.srcPort i) : PublicHolds p before.sockets t.occ.srcPort i := by
  by_cases no : asksPermission (shownBy call) = false
  · exact valid.holds_back saw reached there no holds
  · cases call with
    | permitBootstrap _ _ _ _ ran => exact reached.permit_back ran there here check holds
    | _ => exact (no rfl).elim

/-- The datagram accepted as number `id` waits to go from 0.0.0.0, and may: its check is the one it was
queued with, and a row holds the permission on its port. -/
def UdpGoes (p : PublicProfile) (sockets : p.Sockets) (accepted : List PublicUdpOrdinalEntry) (id : Nat) : Prop :=
  ∃ entry t, accepted[id]? = some entry ∧ entry.sourceEntry = some (.bootstrap t) ∧ t.check = .Unspecified ∧
    ∃ i, PublicHolds p sockets t.occ.srcPort i

/-- A queued entry of the ledger is one of the history. -/
theorem PublicReached.queued_mem (reached : PublicReached p before m) {id : Nat} {entry : PublicUdpOrdinalEntry}
    {t : BootstrapUdpTracked} (read : m.accepted[id]? = some entry) (queued : entry.sourceEntry = some (.bootstrap t)) :
    t ∈ publicBootstraps m.udp.entries := by
  obtain ⟨_, _, _, ordinals⟩ := reached.udp.aligned
  rw [mem_publicBootstraps, ← ordinals.sources]
  exact List.mem_filterMap.mpr ⟨entry, List.mem_of_getElem? read, queued⟩

/-- Along kept bootstraps, a datagram that may go later may go now, where its port has a holder now. -/
theorem UdpGoes.back {old now : p.Sockets} {accepted later : List PublicUdpOrdinalEntry} {id : Nat}
    (kept : UdpLedgerKept accepted later) (inside : id < accepted.length) (goes : UdpGoes p now later id)
    (holder : ∀ entry t, later[id]? = some entry → entry.sourceEntry = some (.bootstrap t) → t.check = .Unspecified →
      ∀ i, PublicHolds p now t.occ.srcPort i → ∃ j, PublicHolds p old t.occ.srcPort j) :
    UdpGoes p old accepted id := by
  obtain ⟨entry', t', read', queued', check', i, holds⟩ := goes
  obtain ⟨entry, t, read, queued, occ, check⟩ := kept.bootstraps id entry' t' inside read' queued'
  obtain ⟨j, held⟩ := holder entry' t' read' queued' check' i holds
  refine ⟨entry, t, read, queued, ?_, j, by rw [← occ]; exact held⟩
  rcases check with same_ | revoked
  · rw [← same_]; exact check'
  · rw [check'] at revoked; cases revoked

/-- **No call makes an accepted datagram one that may go.** -/
theorem PublicCall.Valid.goes_back {call : PublicCall p before after} (valid : call.Valid p m next seen)
    (saw : call.Saw m next seen) (reached : PublicReached p before m)
    (there : PublicReached p after next) {id : Nat} (old : id < m.accepted.length)
    (goes : UdpGoes p after.sockets next.accepted id) : UdpGoes p before.sockets m.accepted id :=
  goes.back valid.follows.ledgerKept old fun _ _ read queued check i holds =>
    ⟨i, valid.bootstrap_back saw reached there (there.queued_mem read queued) check holds⟩

/-- Between two reached states where the log shows no permission call, the same. -/
theorem PublicReached.goes_between (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next) (no : ∀ item ∈ (PublicObservation.udps seen).model, NoPermitItem item) {id : Nat}
    (old : id < m.accepted.length) (goes : UdpGoes p after.sockets next.accepted id) :
    UdpGoes p before.sockets m.accepted id :=
  goes.back follows.ledgerKept old fun _ _ _ _ _ _ holds => reached.held_before there follows no holds

#print axioms PublicCall.Valid.goes_back
#print axioms PublicReached.goes_between

end StackGlue.Poll
