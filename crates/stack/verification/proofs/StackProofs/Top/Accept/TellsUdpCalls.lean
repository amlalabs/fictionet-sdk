import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.TellsUdpCloseRefused
import StackProofs.Top.Accept.UdpAdded
import StackProofs.Top.Accept.UdpBoundCall
import StackProofs.Top.Accept.UdpRefitItems
import StackProofs.Top.Accept.UdpPlaceTaken
import StackProofs.Top.Glue.PollPublicUdpLifecycleRemoveClose
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPermit
import UdpLayer.Top.BoundPort

/-! # `Tells` for the calls that make, bind and close a UDP socket, and for its permission

`tellsCall_udp` is what these calls and the RECEIVEs share: UDP did steps and passed what its record names, and nothing
else happened. With it `TellsCall` is proved here for `close`, `remove_udp`, `permit_ipv4_bootstrap` and
`end_ipv4_bootstrap`, whatever they answer, and for `add_udp` and `bind` answering `Ok`; and for `set_options` and
`take_error`, which call no layer.

The RECEIVEs are in TellsUdpTaken.lean, `add_udp` and `bind` answering `Err` in TellsUdpAddRefused.lean and
TellsUdpBindRefused.lean. NOT PROVED: the three calls of a SEND. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r r' : Records}
  {addressing : iface.Addressing} {handle : sockets.UdpHandle}

/-- **A call whose record is one of UDP's own**, from its arm of `TellsUdp`: TCP did nothing, and no datagram was
accepted. -/
theorem tellsCall_udp {call : PublicCall p before after} (on : onUdpRecord (shownBy call) = true)
    (tells : ∀ {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g : Program} {r : Records}
      {items : List UdpItem} {step : Step},
      StandsWith o s n before m g r → call.Saw m next seen → call.Valid p m next seen →
      PublicReached p after next → StepOf call step → UdpItemsOf (PublicObservation.udps seen) items →
      ∃ told, TellsUdp s (r.and (recordsSeen seen items)) step.addressing (msOf step.now) step.denied []
        (udpCalls (ordinaryIn items)) g told
        (shownBy call)) : TellsCall o s call := by
  intro n m next seen g r step items stands saw valid reached shown read
  obtain ⟨told, onUdp⟩ := tells stands saw valid reached shown read
  have socket : onUdpSocket (shownBy call) = true := by
    generalize shownBy call = c at on ⊢
    cases c <;> first | rfl | exact nomatch on
  have still : call.handsUp = false := by cases call <;> first | rfl | exact nomatch socket
  have none_ : acceptedIn items = [] := by
    rcases saw.udp_record still on with ⟨record, _, rfl⟩ | made
    · cases record <;> · rw [items_of_ran read]; simp [acceptedIn]
    · cases call <;> first
        | exact (made : False).elim
        | (cases on; done)
        | (obtain ⟨_, _, _, _, _, _, settings, step, rfl⟩ := made
           obtain ⟨-, run, passed, rfl⟩ := step.udpRan
           rw [PublicObservation.udps_append] at read
           rw [read.unique (settings.2.2.2.2.2.2.items.append (.of_ran run passed))]
           simp [acceptedIn])
  refine ⟨told, ⟨?_, ?_, ?_⟩, ?_⟩ <;> rw [shown.said]
  · simp only [recordsSeen, (saw.udp_noTcp socket).2]
    generalize shownBy call = c at on ⊢
    cases c <;> first | exact rfl | cases on
  · simpa only [recordsSeen, none_] using onUdp
  all_goals
    generalize shownBy call = c at on ⊢
    cases c <;> first | exact trivial | (cases on; done) | exact nofun

/-- The program holds the socket of an entry its handle selected. -/
private theorem held_of_selected (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot)) :
    handle ∈ g.udps ∧ slot.val = handle.row.val := by
  obtain ⟨_, e, _, _, place, named⟩ := udp_selected_named minted selected
  exact ⟨(program.udps handle).mpr ⟨e, named⟩, place⟩

private theorem tellsUdp_close {answer : core.result.Result Unit sockets.InvalidHandle} {now : p.UdpTable}
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, now))
    (stands : StandsWith o s n before m g r)
    (record : ∃ record, UdpCloseRecord p.udp before.sockets.udp now handle answer record ∧ seen = record.seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (r' : Records) (addressing : iface.Addressing) {clock : Nat}
    {denied : Denied → Prop} :
    ∃ told, TellsUdp s r' addressing clock denied [] (udpCalls (ordinaryIn items)) g told (.udpClose handle answer) := by
  obtain ⟨_, record, rfl⟩ := record
  cases answer with
  | Err _ =>
    obtain rfl := record
    obtain rfl := no_items read rfl
    exact ⟨g, tellsUdp_close_refused stands.reached stands.program minted ran r' addressing⟩
  | Ok _ =>
    obtain ⟨slot, row, _, _, _, selected, there, _, refits, rfl⟩ := record
    obtain ⟨held, place⟩ := held_of_selected stands.program minted selected
    refine ⟨_, rfl, held, rfl, ?_⟩
    rw [items_of_ran read, (itemsOf_read _).1, List.map_append, udpCalls_append_refits _ refits.isRefit]
    cases row with
    | some row =>
      have closes : udpCalls ((udpCloseCalls slot (some row)).map PublicUdpHistoryItem.layerEvent) = [.closed slot] :=
        udpCalls_close ..
      rw [closes]
      cases bound : g.port handle with
      | none => exact fun _ here => ⟨slot, place, List.mem_singleton.mp here⟩
      | some at_ =>
        obtain ⟨e, named⟩ := (stands.program.udps handle).mp held
        obtain rfl : at_.1 = slot :=
          UScalar.eq_of_val_eq (((stands.program.udp handle e named).slot _ _ bound).trans place.symm)
        rfl
    | none =>
      cases bound : g.port handle with
      | none => exact List.forall_mem_nil _
      | some at_ =>
        have known := stands.names.held handle held slot place
        simp only [udpNames, udpNameAt, there, bound, Std.bind_ok, Option.elim, ok.injEq, Prod.mk.injEq] at known
        exact (stands.names.nonzero handle _ _ bound known.2.symm).elim

theorem tellsCall_closeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.close p.udp before.sockets.udp handle = ok (answer, now)) :
    TellsCall o s (PublicCall.closeUdp (p := p) (before := before) handle minted answer now ran) :=
  tellsCall_udp rfl fun stands saw _ _ _ read =>
    tellsUdp_close minted
      (StackEffect.udp_view_close _ ▸ ran) stands ((saw.udp_record rfl rfl).resolve_right id) read _ _

theorem tellsCall_removeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (now : p.Sockets)
    (ran : sockets.SocketSet.remove_udp p.tcp p.udp before.sockets handle = ok (answer, now)) :
    TellsCall o s (PublicCall.removeUdp (p := p) (before := before) handle minted answer now ran) :=
  tellsCall_udp rfl fun stands saw _ _ _ read =>
    tellsUdp_close minted (socketSet_remove_udp_closes ran).1 stands ((saw.udp_record rfl rfl).resolve_right id) read _ _

/-- `end_ipv4_bootstrap` puts no bind, close or RECEIVE on record. -/
theorem tellsCall_endBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (now : p.Sockets)
    (ran : sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, now)) :
    TellsCall o s (PublicCall.endBootstrap (p := p) (before := before) handle minted answer now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items _} stands saw _ _ _ read => ?_
  have calls : udpCalls (ordinaryIn items) = [] := by
    obtain ⟨_, ⟨_, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id <;>
      rw [items_of_ran read] <;> rfl
  rw [calls]
  cases socketSet_end_ipv4_bootstrap_call p.storage.udpLayer.rows p.storage.udpEntries ran with
  | invalidHandle refused => exact ⟨g, rfl, rfl, rfl, fun _ held => stands.program.udp_not_refused held refused⟩
  | noRow selected | ended selected =>
    exact ⟨_, rfl, rfl, (held_of_selected stands.program minted selected.selected).1, nofun, rfl⟩

/-- `permit_ipv4_bootstrap` is given to a socket bound to a port on every address. -/
theorem tellsCall_permitBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.udp.BootstrapError) (now : p.Sockets)
    (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, now)) :
    TellsCall o s (PublicCall.permitBootstrap (p := p) (before := before) handle minted answer now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items _} stands saw _ _ _ read => ?_
  have calls : udpCalls (ordinaryIn items) = [] := by
    obtain ⟨_, record, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
    rcases answer with _ | _ | _
    · obtain ⟨_, _, _, _, rfl⟩ := record; rw [items_of_ran read]; rfl
    · obtain rfl := record; rw [items_of_ran read]; rfl
    · obtain ⟨_, _, rfl⟩ := record; rw [items_of_ran read]; rfl
  rw [calls]
  have given {slot : Usize} {row : Socket p.U p.P}
      (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot))
      (may : UdpMayPermit (udpMemOf p.udp) before.sockets.udp.udp slot row) :
      handle ∈ g.udps ∧ (true = true → (g.port handle).isSome ∧ g.bound handle = none) := by
    obtain ⟨held, place⟩ := held_of_selected stands.program minted selected
    have known := stands.names.held handle held slot place
    simp only [udpNames, udpNameAt, may.read, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] at known
    refine ⟨held, fun _ => ⟨?_, known.1.symm.trans may.every.1⟩⟩
    cases bound : g.port handle with
    | none => rw [bound] at known; exact (may.port known.2).elim
    | some _ => rfl
  cases socketSet_permit_ipv4_bootstrap_call p.storage.udpLayer.rows ran with
  | invalidHandle | refused => exact ⟨g, rfl, rfl, rfl, nofun⟩
  | again selected may | fresh selected may =>
    obtain ⟨held, bound⟩ := given selected may
    exact ⟨_, rfl, rfl, held, bound, rfl⟩

/-- A new socket has the queues that the text says. -/
private theorem StandsWith.queues_added (stands : StandsWith o s n before m g r) {buffers : sockets.layout.UdpBuffers}
    {now : p.Sockets}
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (.Ok handle, now)) :
    ∃ sizes, UdpQueuesAt s handle.row buffers sizes := by
  have table := stands.reached.udp.carrier.table
  obtain ⟨-, -, slot, row, place, there, sized⟩ := (socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries
    p.storage.udpMemory table ran).1.opened p.storage.udpEntries p.storage.udpLayer p.storage.udpMemory table
  unfold UdpQueuesAt
  cases gives : s.udpAtOpen with
  | true => exact ⟨_, rfl⟩
  | false =>
    rcases sized with ⟨-, held, has, entries, octets⟩ | ⟨opens, -⟩
    · have own := (stands.sizes.places_after stands.reached (.addUdp buffers _ now ran) gives slot row there).read there
      cases Library.ok_inj (has.symm.trans own)
      exact ⟨_, rfl, place ▸ entries, place ▸ octets⟩
    · simp [stands.sizes.atOpen, gives] at opens

/-- A socket the program holds is in one of the places. -/
private theorem udp_place_inside (reached : PublicReached p before m) (records : RecordsOf n m r)
    (holds : StackAcceptJoin.HoldsSettings s m) {e : sockets.UdpEntry} (named : UdpNamed before.sockets handle e) : handle.row.val < udpPlacesNow s r := by
  obtain ⟨-, ⟨entries, read, here⟩, -⟩ := named
  obtain ⟨_, read', length, -⟩ := reached.udp.carrier.table.backing
  cases Library.ok_inj (read.symm.trans read')
  rw [udpPlacesNow_eq reached records holds, ← length]
  exact (List.getElem?_eq_some_iff.mp here).1

theorem tellsCall_setUdpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.udp.UdpOptions) (made : MadeByNew options.ip_options)
    (answer : core.result.Result Unit sockets.udp.UdpOptionsError) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.set_options p.udp before.sockets.udp handle options = ok (answer, now)) :
    TellsCall o s (PublicCall.setUdpOptions (p := p) (before := before) handle minted options made answer now ran) :=
  tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun _ stands =>
    ⟨_, rfl, tellsUdp_options stands.program minted (StackEffect.udp_view_set_options _ ▸ ran) _ _, nofun⟩

theorem tellsCall_takeUdpError (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, now)) :
    TellsCall o s (PublicCall.takeUdpError (p := p) (before := before) handle minted answer now ran) :=
  tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun _ stands =>
    ⟨_, rfl, tellsUdp_error stands.program minted (StackEffect.udp_view_take_error _ ▸ ran) _ _, nofun⟩

theorem tellsCall_addUdp_given {buffers : sockets.layout.UdpBuffers} (handle : sockets.UdpHandle) (now : p.Sockets)
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (.Ok handle, now)) :
    TellsCall o s (PublicCall.addUdp (p := p) (before := before) buffers (.Ok handle) now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items _} stands saw valid reached _ read => ?_
  obtain ⟨_, ⟨_, _, _, -, refits, rfl⟩, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
  obtain ⟨sizes, sized⟩ := stands.queues_added ran
  obtain ⟨-, fresh, apart, table⟩ := stands.program.udpTable.added (sizes := sizes) stands.reached.udp.carrier.table ran
  obtain ⟨_, named⟩ := (table.udps handle).mp List.mem_cons_self
  have inside := udp_place_inside (before := { before with sockets := now }) reached
    (stands.records.step valid read) (stands.holds.follows valid.follows) named
  obtain rfl := items_of_ran read
  exact ⟨_, rfl, udpCalls_refit_items refits.isRefit, fresh, apart, inside, sizes, sized, rfl⟩

theorem tellsCall_bindUdp_taken (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (now : p.Sockets)
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (.Ok (), now)) :
    TellsCall o s (PublicCall.bindUdp (p := p) (before := before) handle minted endpoint (.Ok ()) now ran) := by
  refine tellsCall_udp rfl fun {n m next seen g r items _} stands saw _ _ _ read => ?_
  obtain ⟨_, _, table, slot, _, port, ⟨selected, there, free⟩, place, ⟨_, bound⟩, calls⟩ := udpBind_calls saw read
  obtain ⟨nonzero, asked, address⟩ := bind_at_port _ bound
  obtain ⟨held, here⟩ := held_of_selected stands.program minted ((table.row_of handle).symm.trans selected)
  have known := (congrFun (table.aged.rows.names p.storage.udpLayer.rows) slot).trans (stands.names.held handle held _ here)
  simp only [udpNameAt, there, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq, free.port] at known
  have unbound : g.port handle = none := by
    cases bound : g.port handle with
    | none => rfl
    | some at_ => rw [bound] at known; exact (stands.names.nonzero handle _ _ bound known.2.symm).elim
  exact ⟨_, rfl, held, unbound, port, slot, place, calls, nonzero, address, asked, rfl⟩

#print axioms tellsCall_closeUdp
#print axioms tellsCall_removeUdp
#print axioms tellsCall_endBootstrap
#print axioms tellsCall_permitBootstrap
#print axioms tellsCall_addUdp_given
#print axioms tellsCall_bindUdp_taken

end StackAccept
