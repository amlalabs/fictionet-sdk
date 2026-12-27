import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePermission

/-! # `permit_ipv4_bootstrap` on the history

Refused, the host and the rows are as they were. Permitted, the model's host has the
port's permission. When the row did not have it before, each datagram queued from 0.0.0.0
on the port is revoked, at its place and with its octets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
private abbrev uRowsPt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The ports with the permission once the row `slot` has it, alone on its port. -/
private theorem boot_permitted {mem : memory.Memory UM U P Rows Addr} (laws : RowsLawful (uRowsPt mem)) {c : Cfg}
    {before after : Rows} {ports : List Udp.Host.ReceivePort} {n slot : Usize} {row : Socket U P} {f : Meta → Meta}
    (boot : BootOk mem c before ports n) (on : c.boot = .Acquiring) (inside : slot.val < n.val)
    (kept : UdpRowsRechecked mem f before after) (read : (uRowsPt mem).row before slot = ok (some row))
    (bound : row.port ≠ 0#u16) (every : row.address = none ∧ row.remote = none)
    (alone : ∀ j other, (uRowsPt mem).row before j = ok (some other) → j ≠ slot → other.port ≠ row.port)
    (flag : ∀ i old new, (uRowsPt mem).row before i = ok (some old) → (uRowsPt mem).row after i = ok (some new) →
      new.bootstrap = if i = slot then .Acquiring else old.bootstrap) :
    BootOk mem c after (portOfSock row :: ports.filter (fun x => x != portOfSock row)) n := by
  have back : ∀ {i new}, (uRowsPt mem).row after i = ok (some new) → ∃ old, (uRowsPt mem).row before i = ok (some old) ∧
      new = { old with bootstrap := new.bootstrap, tx := new.tx } := by
    intro i new now
    obtain ⟨o, _, was, _⟩ := laws.1 before i
    cases o with
    | none => cases Library.ok_inj ((kept.none_ i was).symm.trans now)
    | some old =>
      obtain ⟨new', now', same_, _⟩ := kept.row i old was
      obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans now'))
      exact ⟨old, was, same_⟩
  have portOf : ∀ {old new : Socket U P}, new = { old with bootstrap := new.bootstrap, tx := new.tx } →
      portOfSock new = portOfSock old := fun same_ => by rw [same_]; rfl
  refine { mode := boot.mode, ports := fun p => ?_, acquiring := fun i new hi now held => ?_ }
  · rw [List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro (rfl | ⟨here, ne⟩)
      · obtain ⟨new, now, same_, _⟩ := kept.row slot row read
        exact ⟨slot, new, { lt := inside, row := now, bound := by rw [same_]; exact bound
                            acquiring := (flag slot row new read now).trans (ite_eq_left rfl), boot := on }, (portOf same_).symm⟩
      · obtain ⟨i, old, at_, rfl⟩ := (boot.ports p).1 here
        have apart : i ≠ slot := fun e => by
          subst e
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans at_.row)); exact ne rfl
        obtain ⟨new, now, same_, _⟩ := kept.row i old at_.row
        exact ⟨i, new, { lt := at_.lt, row := now, bound := by rw [same_]; exact at_.bound
                         acquiring := (flag i old new at_.row now).trans ((ite_eq_right apart).trans at_.acquiring)
                         boot := on }, (portOf same_).symm⟩
    · rintro ⟨i, new, at_, rfl⟩
      obtain ⟨old, was, same_⟩ := back at_.row
      by_cases here : i = slot
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
        exact .inl (portOf same_)
      · refine .inr ⟨(boot.ports _).2 ⟨i, old, { lt := at_.lt, row := was, bound := ?_, acquiring := ?_, boot := on },
          portOf same_⟩, fun e => alone i old was here ?_⟩
        · have := at_.bound; rw [same_] at this; exact this
        · exact ((flag i old new was at_.row).trans (ite_eq_right here)).symm.trans at_.acquiring
        · rw [portOf same_] at e
          exact UScalar.eq_of_val_eq (by simpa [portOfSock] using congrArg (·.port) e)
  · obtain ⟨old, was, same_⟩ := back now
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
      exact ⟨by rw [same_]; exact bound, by rw [same_]; exact every.1, by rw [same_]; exact every.2⟩
    · have sock := boot.acquiring i old hi was (((flag i old new was now).trans (ite_eq_right here)).symm.trans held)
      exact ⟨by rw [same_]; exact sock.port_ne, by rw [same_]; exact sock.address, by rw [same_]; exact sock.remote⟩

/-- The public call on the history's state, whatever it answered. `o` is the model's answer
for the row, and `g` what becomes of the entries. -/
theorem PublicSourceState.permit {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {before after : Sockets} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (st : PublicSourceState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n before.udp.udp l h q tagged entries
      lookups refusal) (call : UdpPermitCall udp before handle answer after) (out : Slice U8) :
    (answer = .Err .InvalidHandle ∧ after = before) ∨ ∃ slot,
      sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot) ∧
      ((∃ why q', answer = .Err (.Refused why) ∧ after = before ∧
          PublicSourceState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n after.udp.udp
            (l ++ [.configured (.pull (.base (.ordinary (.step
              (.permitBootstrap (handlePort (publicUdpPortHistory h) slot)) (.bootstrap .refused)))))])
            (h ++ (udpPermitItems slot .Refused out).map PublicUdpHistoryItem.layerEvent) q' tagged entries lookups
            refusal) ∨
        ∃ row q', answer = .Ok () ∧ UdpMayPermit udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp slot row ∧
          PublicSourceState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n after.udp.udp
            (l ++ [.configured (.pull (.base (.ordinary (.step
              (.permitBootstrap (handlePort (publicUdpPortHistory h) slot)) (.bootstrap .permitted)))))])
            (h ++ (udpPermitItems slot .Permitted out).map PublicUdpHistoryItem.layerEvent) q' tagged
            (entries.map (match row.bootstrap with | .Acquiring => id | .Off => .permittedOn row.port)) lookups
            refusal) := by
  have laws := storage.rows
  have host : ∀ {slot row}, (uRowsPt udp.fictionet_layer_udpmemoryMemoryInst).row before.udp.udp.rows slot =
      ok (some row) → row.port ≠ 0#u16 → slot.val < n.val ∧
        handlePort (publicUdpPortHistory h) slot = portOfSock row := by
    intro slot row read bound
    have inside : slot.val < n.val := by
      by_contra past
      cases Library.ok_inj (read.symm.trans (laws.2.2.1 _ _ slot st.body.count (Nat.le_of_not_lt past)))
    exact ⟨inside, ((st.body.fifo slot row inside read).handle).trans (ite_eq_right bound)⟩
  have step : ∀ {slot row}, UdpMayPermit udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp slot row →
      Udp.Host.Step (Message := Msg) q.res.udp.host
        (.permitBootstrap (handlePort (publicUdpPortHistory h) slot)) (.bootstrap (bootstrapOf .Permitted))
        { q.res.udp.host with
          bootstrap := portOfSock row :: q.res.udp.host.bootstrap.filter (fun x => x != portOfSock row) } := by
    intro slot row may
    obtain ⟨inside, is_⟩ := host may.read may.port
    rw [is_]
    have mem_ : portOfSock row ∈ q.res.udp.host.ports := (st.body.ports _).2 ⟨slot, row, ⟨inside, may.read, may.port⟩, rfl⟩
    refine ⟨mem_, UdpClause.bootstrapBinding_iff.2
      { port_ne := fun z => may.port (UScalar.eq_of_val_eq (by simpa [portOfSock] using z))
        address := .inl (by simp [portOfSock, may.every.1])
        remote := by simp [portOfSock, may.every.2, remoteOf]
        alone := fun p' here ne same_ => ?_ }, rfl⟩
    obtain ⟨j, other, at_, rfl⟩ := (st.body.ports p').1 here
    by_cases there : j = slot
    · subst there
      obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans at_.row)); exact ne rfl
    · exact may.alone j other at_.row there (UScalar.eq_of_val_eq (by simpa [portOfSock] using same_))
  have on : ∀ {slot row}, UdpMayPermit udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp slot row →
      (cfgWithLive c₀ q.live).boot = .Acquiring := by
    intro slot row may
    rw [← st.body.bootstrapMode]
    have := may.on
    generalize is_ : true = result at this
    cases UdpEffect.bootstrap_mode_acquiring_to_run this with
    | disabled _ => cases is_
    | enabled _ => cases m : before.udp.udp.bootstrap.mode <;> simp [m, UdpEffect.isBootstrapAcquiring] at is_ ⊢
  have reads_same : UdpRowsRechecked udp.fictionet_layer_udpmemoryMemoryInst id before.udp.udp.rows before.udp.udp.rows :=
    .of_same rfl fun _ => rfl
  -- The returned row that has the permission: it had it, or it is the one permitted now.
  have allowed : ∀ {slot row f}, UdpMayPermit udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp slot row →
      UdpRowsRechecked udp.fictionet_layer_udpmemoryMemoryInst f before.udp.udp.rows after.udp.udp.rows →
      ∀ i new, (uRowsPt udp.fictionet_layer_udpmemoryMemoryInst).row after.udp.udp.rows i = ok (some new) →
        new.bootstrap = .Acquiring → (cfgWithLive c₀ q.live).boot = .Acquiring := fun may _ _ _ _ _ => on may
  cases call with
  | invalidHandle => exact .inl ⟨rfl, rfl⟩
  | @refused slot why named reason =>
    obtain ⟨q', _, next⟩ := st.permission (slot := slot) (o := .Refused) storage .refl reads_same rfl st.body.boot
      (fun i row read => (st.checks i row read).1) (by simp [Udp.Host.Step, bootstrapOf]) out
    exact .inr ⟨slot, named, .inl ⟨why, q', rfl, rfl, by rw [List.map_id] at next; exact next⟩⟩
  | @again _ slot row named may held rows gen frame =>
    have fields : after.udp.udp = { before.udp.udp with rows := after.udp.udp.rows } := by rw [frame]
    have kept : UdpRowsRechecked udp.fictionet_layer_udpmemoryMemoryInst id before.udp.udp.rows after.udp.udp.rows :=
      .of_same rows.count rows.rows
    have flag : ∀ i old new, (uRowsPt udp.fictionet_layer_udpmemoryMemoryInst).row before.udp.udp.rows i =
        ok (some old) → (uRowsPt udp.fictionet_layer_udpmemoryMemoryInst).row after.udp.udp.rows i = ok (some new) →
        new.bootstrap = if i = slot then .Acquiring else old.bootstrap := by
      intro i old new was now
      obtain rfl := Option.some.inj (Library.ok_inj (((rows.rows i).trans was).symm.trans now))
      split
      · rename_i here; subst here
        obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans was)); exact held
      · rfl
    obtain ⟨q', _, next⟩ := st.permission (slot := slot) (o := .Permitted) storage .refl kept fields
      (boot_permitted laws st.body.boot (on may) (host may.read may.port).1 kept may.read may.port may.every may.alone
        flag) (allowed may kept) (step may) out
    refine .inr ⟨slot, named, .inr ⟨row, q', rfl, may, ?_⟩⟩
    rw [held]; exact next
  | @fresh _ slot m row revoked tx named may off count revoke rows gen frame =>
    have fields : after.udp.udp = { before.udp.udp with rows := after.udp.udp.rows } := by rw [frame]
    obtain ⟨kept, flag⟩ := udpRowsRechecked_of_fresh storage count revoke rows
    obtain ⟨q', _, next⟩ := st.permission (slot := slot) (o := .Permitted) storage
      (publicSource_permittedOn_rewrite row.port) kept fields (boot_permitted laws st.body.boot (on may)
        (host may.read may.port).1 kept may.read may.port may.every may.alone flag) (allowed may kept) (step may) out
    refine .inr ⟨slot, named, .inr ⟨row, q', rfl, may, ?_⟩⟩
    rw [off]; exact next

end StackGlue.Poll
