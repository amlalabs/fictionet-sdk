import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.BootstrapHeld
import StackProofs.Top.Glue.PollNetTraceUdpSendPushes
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd

/-! # A row that holds the permission is the row its datagrams were queued on

A datagram queued under the permission to send from 0.0.0.0, with the check it was queued with, may
go only by a holder of its port. That holder is the socket that queued it (`UdpHolderOwns`): a send
queues on its own row's port, and no call leaves a new holder without revoking what waits. So when a
socket gives the permission back, none of its datagrams may go. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Native

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {n n' : Usize}
  {before after : Udp UM U P Rows Addr} {entries entries' : List BootstrapUdpTracked}

/-- A holder of the port of a datagram that kept its check is the row the datagram is queued on. -/
def UdpHolderOwns (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr)
    (entries : List BootstrapUdpTracked) : Prop :=
  ∀ t ∈ entries, t.check = .Unspecified → ∀ i, UdpHolds mem u t.occ.srcPort i → i = t.occ.slot

/-- The same of a native entry of a queue. -/
theorem UdpHolderOwns.queued (owns : UdpHolderOwns mem before entries) (table : BootstrapUdpTable mem n before entries)
    {i slot : Usize} {row : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {k : Nat} {m : Meta}
    {port : U16} {tos : U8} {hop : Option U8} {df : fictionet_interface_datagrams.DfMode}
    {options : fictionet_interface_datagrams.Leading}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before.rows slot = ok (some row))
    (view : UdpTxView mem row.tx es met pay) (at_ : es[k]? = some m)
    (is_ : m.entry = .Outbound port .Unspecified tos hop df options) (holds : UdpHolds mem before port i) : i = slot := by
  obtain ⟨t, here, rfl, rfl⟩ := table.complete slot row es met pay k m read view at_ ⟨_, _, _, _, _, _, is_, .inl rfl⟩
  obtain ⟨m', found, entry⟩ := table.tracked t here row es met pay read view
  obtain rfl := Option.some.inj (found.symm.trans at_)
  obtain ⟨port_, check, _⟩ := Entry.Outbound.inj (entry.entryEq.symm.trans is_)
  exact owns t here check i (by rw [port_]; exact holds)

/-- A send queues on its own row's port, so the holder still owns every datagram. -/
theorem UdpHolderOwns.sent (owns : UdpHolderOwns mem before entries) (table : BootstrapUdpTable mem n before entries)
    (next : BootstrapUdpTable mem n' after entries') {slot : Usize} {row : Socket U P} {tx : Queue U P}
    {es waited : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {x : Meta} {check : SourceCheck} {tos : U8}
    {hop : Option U8} {df : fictionet_interface_datagrams.DfMode}
    {options : fictionet_interface_datagrams.Leading}
    (wrote : UdpSendRowWritten mem before after slot row { row with tx := tx })
    (pushed : UdpSendPushed mem row.tx tx es waited met met' pay pay' x)
    (is_ : x.entry = .Outbound row.port check tos hop df options) : UdpHolderOwns mem after entries' := by
  intro t here kept i holds
  have back : UdpHolds mem before t.occ.srcPort i := by
    obtain ⟨r, read, port, boot⟩ := holds
    by_cases at_ : i = slot
    · subst at_
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.written.symm.trans read))
      exact ⟨row, wrote.read, port, boot⟩
    · exact ⟨r, (wrote.other i at_).symm.trans read, port, boot⟩
  obtain ⟨own, read⟩ := next.present t here
  by_cases at_ : t.occ.slot = slot
  · obtain ⟨m, found, entry⟩ := next.tracked t here _ _ met' pay' (by rw [at_]; exact wrote.written) pushed.after
    have was := entry.entryEq
    rw [kept] at was
    rw [at_]
    by_cases old : t.pos < waited.length
    · rw [List.getElem?_append_left old] at found
      have same_ := congrArg (·[t.pos]?) pushed.keeps
      simp only [List.getElem?_map, found, Option.map_some] at same_
      obtain ⟨_, was_, same_⟩ := Option.map_eq_some_iff.mp same_.symm
      exact owns.queued table wrote.read pushed.before was_ ((congrArg (·.entry) same_).trans was) back
    · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at found
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? found)
      have port := (Entry.Outbound.inj (was.symm.trans is_)).1
      obtain ⟨r, readI, portI, boot⟩ := holds
      by_contra apart
      exact next.alone i slot r _ readI boot wrote.written (Ne.symm apart) (port.symm.trans portI.symm)
  · obtain ⟨_, _, _, v⟩ := next.views _ own read
    obtain ⟨m, found, entry⟩ := next.tracked t here own _ _ _ read v
    have was := entry.entryEq
    rw [kept] at was
    exact owns.queued table ((wrote.other _ at_).symm.trans read) v found was back

end Native

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- The holders of a socket set own the datagrams of the ledger's sources. -/
abbrev PublicHolderOwns (p : PublicProfile) (sockets : p.Sockets) (entries : List PublicSourceEntry) : Prop :=
  UdpHolderOwns p.udp.fictionet_layer_udpmemoryMemoryInst sockets.udp.udp (publicBootstraps entries)

/-- Whether the call queued a datagram. -/
def PublicCall.queuesDatagram {before after : p.State} : PublicCall p before after → Bool
  | .udpSendSlice _ _ _ _ (.Ok _) _ _ | .udpSendWritten _ _ (.Ok _) _ _ => true
  | _ => false

/-- A call that queues no datagram: what may go had its holder, and its place, before the call. -/
theorem PublicCall.Valid.owns_quiet {call : PublicCall p before after} (valid : call.Valid p m next seen)
    (saw : call.Saw m next seen) (reached : PublicReached p before m) (there : PublicReached p after next)
    (none_ : (PublicObservation.udps seen).sends = []) (owns : PublicHolderOwns p before.sockets m.udp.entries) :
    PublicHolderOwns p after.sockets next.udp.entries := by
  intro t' here check' i holds
  obtain ⟨_, _, _, ordinals⟩ := reached.udp.aligned
  obtain ⟨_, _, _, ordinals'⟩ := there.udp.aligned
  have length : next.accepted.length = m.accepted.length := by
    have a := congrArg List.length ordinals.sends
    have b := congrArg List.length ordinals'.sends
    rw [valid.follows.udpLog, PublicUdpLog.sends_append, none_, List.append_nil] at b
    simpa using b.trans a.symm
  have mem_ := mem_publicBootstraps.mp here
  rw [← ordinals'.sources] at mem_
  obtain ⟨entry', listed, queued'⟩ := List.mem_filterMap.mp mem_
  obtain ⟨id, read'⟩ := List.getElem?_of_mem listed
  have inside : id < m.accepted.length := length ▸ (List.getElem?_eq_some_iff.mp read').1
  obtain ⟨entry, t, read, queued, occ, check⟩ := valid.follows.ledgerKept.bootstraps id entry' t' inside read' queued'
  have held := valid.bootstrap_back saw reached there here check' holds
  rw [occ] at held ⊢
  refine owns t (reached.queued_mem read queued) ?_ i held
  rcases check with same_ | revoked
  · rw [← same_]; exact check'
  · rw [check'] at revoked; cases revoked

/-- A push keeps the holder the owner. -/
private theorem PublicReached.owns_pushed {table : p.UdpTable} (reached : PublicReached p before m)
    (push : UdpPushReceipt before table) (there : PublicReached p (before.withUdp table) next)
    (owns : PublicHolderOwns p before.sockets m.udp.entries) :
    PublicHolderOwns p (before.withUdp table).sockets next.udp.entries := by
  obtain ⟨s, sends, push⟩ := reached.pushExact push
  obtain ⟨row, _, _, _, _, _, _, _, _, wrote, pushed, is_⟩ := push.queued
  have port : s.srcPort = row.port := by
    cases sends with
    | slice input => exact congrArg (·.port) (Option.some.inj (Library.ok_inj (input.rowAt.symm.trans wrote.read)))
    | written _ read => exact congrArg (·.port) (Option.some.inj (Library.ok_inj (read.symm.trans wrote.read)))
  exact owns.sent reached.bootstrapTable there.bootstrapTable wrote pushed (port ▸ is_.entry)

/-- **Every call keeps the holder the owner.** -/
theorem PublicCall.Valid.owns {call : PublicCall p before after} (valid : call.Valid p m next seen)
    (saw : call.Saw m next seen) (reached : PublicReached p before m) (there : PublicReached p after next)
    (quiet : call.queuesDatagram = false → (PublicObservation.udps seen).sends = [])
    (owns : PublicHolderOwns p before.sockets m.udp.entries) : PublicHolderOwns p after.sockets next.udp.entries := by
  by_cases none_ : call.queuesDatagram = false
  · exact valid.owns_quiet saw reached there (quiet none_) owns
  cases call with
  | udpSendSlice _ _ _ _ answer _ ran =>
    rw [StackEffect.udp_view_send_slice] at ran
    cases answer with
    | Err _ => exact (none_ rfl).elim
    | Ok _ => exact reached.owns_pushed (.slice _ _ _ ran) there owns
  | udpSendWritten _ _ answer _ ran =>
    rw [StackEffect.udp_view_send_written] at ran
    cases answer with
    | Err _ => exact (none_ rfl).elim
    | Ok _ => exact reached.owns_pushed (.written _ ran) there owns
  | _ => exact (none_ rfl).elim

/-- **A socket that gave the permission back has no datagram that may go.** -/
theorem PublicReached.ended_not_goes {handle : sockets.UdpHandle} {told : p.Sockets}
    (ran : sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (.Ok (), told))
    (there : PublicReached p (before.withSockets told) next) (owns : PublicHolderOwns p told next.udp.entries)
    {id : Nat} {entry : PublicUdpOrdinalEntry} (read : next.accepted[id]? = some entry)
    (slot : entry.accepted.slot.val = handle.row.val) : ¬ UdpGoes p told next.accepted id := by
  rintro ⟨entry', t, read', queued, check, i, holds⟩
  obtain rfl := Option.some.inj (read.symm.trans read')
  have sends : t.occ.Sends entry.accepted := by
    obtain ⟨_, ledger, _⟩ := there.udp.ledger
    obtain ⟨place, placed, is_⟩ := Option.bind_eq_some_iff.mp queued
    have held := ledger.holds entry (List.mem_of_getElem? read) place placed
    cases place with
    | source e => obtain rfl := Option.some.inj is_; exact held
    | _ => cases is_
  have own := owns t (there.queued_mem read queued) check i holds
  have at_ : i.val = handle.row.val := by rw [own, sends.slot]; exact slot
  obtain ⟨row, now, _, boot⟩ := holds
  cases socketSet_end_ipv4_bootstrap_call p.storage.udpLayer.rows p.storage.udpEntries ran with
  | noRow selected missing =>
    obtain rfl := UScalar.eq_of_val_eq (at_.trans selected.row.symm)
    cases Library.ok_inj (now.symm.trans missing)
  | ended selected rows =>
    obtain rfl := UScalar.eq_of_val_eq (at_.trans selected.row.symm)
    obtain rfl := Option.some.inj (Library.ok_inj (rows.wrote.symm.trans now))
    cases boot

#print axioms PublicCall.Valid.owns
#print axioms PublicReached.ended_not_goes

end StackGlue.Poll
