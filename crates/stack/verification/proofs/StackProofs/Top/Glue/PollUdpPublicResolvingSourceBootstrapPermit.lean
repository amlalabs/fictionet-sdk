import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEntry
import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import UdpLayer.Effect.RevokeEnded
import UdpLayer.Effect.PortShared
import FictionetStack.Groups.sockets_udp_BootstrapError
import UdpLayer.Top.RowsAged

/-! # What `SocketSet.permit_ipv4_bootstrap` does

One case for each native answer, read off the returned call. No case asks for a fact
about the table. A refusal gives back the socket set it was given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
private abbrev uRowsBp (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Why the row at `slot` may not have the permission. -/
inductive UdpPermitRefused (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (slot : Usize) :
    BootstrapRefusal → Prop
  | notAcquiring (off : BootstrapMode.acquiring mem u.bootstrap = ok false) : UdpPermitRefused mem u slot .NotAcquiring
  | noRow (on : BootstrapMode.acquiring mem u.bootstrap = ok true)
      (missing : (uRowsBp mem).row u.rows slot = ok none) : UdpPermitRefused mem u slot .NotBound
  | unbound {row : Socket U P} (on : BootstrapMode.acquiring mem u.bootstrap = ok true)
      (read : (uRowsBp mem).row u.rows slot = ok (some row)) (port : row.port = 0#u16) :
      UdpPermitRefused mem u slot .NotBound
  | addressed {row : Socket U P} (on : BootstrapMode.acquiring mem u.bootstrap = ok true)
      (read : (uRowsBp mem).row u.rows slot = ok (some row)) (port : row.port ≠ 0#u16)
      (named : ¬ (row.address = none ∧ row.remote = none)) : UdpPermitRefused mem u slot .NotAnyIpv4
  | shared {row other : Socket U P} {j : Usize} (on : BootstrapMode.acquiring mem u.bootstrap = ok true)
      (read : (uRowsBp mem).row u.rows slot = ok (some row)) (port : row.port ≠ 0#u16)
      (every : row.address = none ∧ row.remote = none) (apart : j ≠ slot)
      (there : (uRowsBp mem).row u.rows j = ok (some other)) (same_ : other.port = row.port) :
      UdpPermitRefused mem u slot .PortShared

/-- The row at `slot` may have the permission. -/
structure UdpMayPermit (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (slot : Usize) (row : Socket U P) :
    Prop where
  on : BootstrapMode.acquiring mem u.bootstrap = ok true
  read : (uRowsBp mem).row u.rows slot = ok (some row)
  port : row.port ≠ 0#u16
  every : row.address = none ∧ row.remote = none
  alone : ∀ j other, (uRowsBp mem).row u.rows j = ok (some other) → j ≠ slot → other.port ≠ row.port

/-- What one `permit_ipv4_bootstrap` answered, and the socket set it left. -/
inductive UdpPermitCall (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Sockets)
    (handle : sockets.UdpHandle) : core.result.Result Unit sockets.udp.BootstrapError → Sockets → Prop
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Err ())) :
      UdpPermitCall udp before handle (.Err .InvalidHandle) before
  | refused {slot : Usize} {why : BootstrapRefusal}
      (named : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
      (reason : UdpPermitRefused (memOf udp) before.udp.udp slot why) :
      UdpPermitCall udp before handle (.Err (.Refused why)) before
  /-- The socket had the permission already: every row reads as it did, so no queued
  datagram is revoked. -/
  | again {after : Sockets} {slot : Usize} {row : Socket U P}
      (named : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
      (may : UdpMayPermit (memOf udp) before.udp.udp slot row) (held : row.bootstrap = .Acquiring)
      (rows : UdpSplitRowsSame udp before.udp.udp.rows after.udp.udp.rows)
      (gen : facade.aux_gen_set before.config_gen true = ok after.config_gen)
      (frame : after = { before with udp := { before.udp with udp := { before.udp.udp with
        rows := after.udp.udp.rows } }, config_gen := after.config_gen }) :
      UdpPermitCall udp before handle (.Ok ()) after
  /-- A new permission: first every row's datagrams queued from 0.0.0.0 on this port
  are revoked, then this row gets it. -/
  | fresh {after : Sockets} {slot n : Usize} {row : Socket U P} {revoked : Rows} {tx : Queue U P}
      (named : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
      (may : UdpMayPermit (memOf udp) before.udp.udp slot row) (off : row.bootstrap = .Off)
      (count : (rowsOf udp).count before.udp.udp.rows = ok n)
      (revoke : RevokeRowsOut (memOf udp) row.port n 0#usize before.udp.udp.rows revoked)
      (rows : UdpSplitRowWritten udp revoked after.udp.udp.rows slot { row with tx := tx }
        { row with tx := tx, bootstrap := .Acquiring })
      (gen : facade.aux_gen_set before.config_gen true = ok after.config_gen)
      (frame : after = { before with udp := { before.udp with udp := { before.udp.udp with
        rows := after.udp.udp.rows } }, config_gen := after.config_gen }) :
      UdpPermitCall udp before handle (.Ok ()) after

/-- The scan for another row on the port finds one only where there is one. -/
theorem udpPortShared_true {mem : memory.Memory UM U P Rows Addr} {u : UdpState} {slot : Usize} {port : U16}
    (ran : Udp.port_shared mem u slot port = ok true) :
    ∃ j other, j ≠ slot ∧ (uRowsBp mem).row u.rows j = ok (some other) ∧ other.port = port := by
  unfold Udp.port_shared at ran
  obtain ⟨count, _, ran⟩ := Library.bind_ok_inv ran
  have scan : ∀ (k : Nat) (at_ : Usize), count.val - at_.val = k →
      Udp.port_shared_loop mem u.rows slot port count at_ = ok true →
      ∃ j other, j ≠ slot ∧ (uRowsBp mem).row u.rows j = ok (some other) ∧ other.port = port := by
    intro k
    induction k with
    | zero =>
      intro at_ hk run
      rw [Udp.port_shared_loop] at run
      have past : ¬ at_ < count := by scalar_tac
      simp [past] at run
    | succ k ih =>
      intro at_ hk run
      rw [Udp.port_shared_loop] at run
      have before_ : at_ < count := by scalar_tac
      simp only [before_, ↓reduceIte] at run
      obtain ⟨next, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have value' : next.val = at_.val + 1 := by rw [value]; rfl
      obtain ⟨o, read, run⟩ := Library.bind_ok_inv run
      cases o with
      | none =>
        simp only [add, Std.bind_ok] at run
        exact ih next (by omega) run
      | some other =>
        dsimp only at run
        split at run
        · rename_i hit
          obtain ⟨apart, port_⟩ : at_ ≠ slot ∧ other.port = port := by simpa using hit
          exact ⟨at_, other, apart, read, port_⟩
        · simp only [add, Std.bind_ok] at run
          exact ih next (by omega) run
  exact scan _ _ rfl ran

/-- What a returned `revoke_ended` left of every row. -/
theorem udpRevokeEnded_rows {mem : memory.Memory UM U P Rows Addr} (laws : RowsLawful (uRowsBp mem))
    {u u' : UdpState} {port : U16} (ran : Udp.revoke_ended mem u port = ok u') :
    ∃ n rows, (uRowsBp mem).count u.rows = ok n ∧ u' = { u with rows := rows } ∧
      RevokeRowsOut mem port n 0#usize u.rows rows := by
  unfold Udp.revoke_ended at ran
  obtain ⟨count, counted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rows, run, ran⟩ := Library.bind_ok_inv ran
  have scan : ∀ (k : Nat) (at_ : Usize) (t t' : Rows), count.val - at_.val = k →
      Udp.revoke_ended_loop mem t port count at_ = ok t' → RevokeRowsOut mem port count at_ t t' := by
    intro k
    induction k with
    | zero =>
      intro at_ t t' hk run
      rw [Udp.revoke_ended_loop] at run
      have past : ¬ at_ < count := by scalar_tac
      simp only [past, ↓reduceIte] at run
      obtain rfl := Library.ok_inj run
      exact { count := rfl, outside := fun _ _ => rfl, revoked := fun j h h' => by omega }
    | succ k ih =>
      intro at_ t t' hk run
      rw [Udp.revoke_ended_loop] at run
      have before_ : at_ < count := by scalar_tac
      simp only [before_, ↓reduceIte] at run
      obtain ⟨next, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have value' : next.val = at_.val + 1 := by rw [value]; rfl
      obtain ⟨o, back, read, mutable⟩ := laws.1 t at_
      rw [mutable, Std.bind_ok] at run
      obtain ⟨t₁, step, run⟩ := Library.bind_ok_inv run
      rw [add, Std.bind_ok] at run
      have rest := ih next t₁ t' (by omega) run
      have first : (uRowsBp mem).count t₁ = (uRowsBp mem).count t ∧
          (∀ j, j ≠ at_ → (uRowsBp mem).row t₁ j = (uRowsBp mem).row t j) ∧ RevokedRow mem port t t₁ at_ := by
        cases o with
        | none =>
          obtain rfl := Library.ok_inj step
          rw [laws.2.2.2 t at_ back mutable]
          exact ⟨rfl, fun _ _ => rfl, .empty read read⟩
        | some row =>
          obtain ⟨q, call, step⟩ := Library.bind_ok_inv step
          obtain rfl := Library.ok_inj step
          obtain ⟨c, each⟩ := laws.2.1 t at_ row back mutable { row with tx := q }
          exact ⟨c, fun j h => (each j).trans (ite_eq_right h), .socket read call ((each at_).trans (ite_eq_left rfl))⟩
      obtain ⟨c, others, mine⟩ := first
      refine { count := rest.count.trans c, outside := fun j h => ?_, revoked := fun j h h' => ?_ }
      · exact (rest.outside j (by omega)).trans (others j fun e => by subst e; omega)
      · by_cases here : j = at_
        · subst here
          have kept := rest.outside j (by omega)
          cases mine with
          | empty b a => exact .empty b (kept.trans a)
          | socket b call a => exact .socket b call (kept.trans a)
        · have apart : at_.val ≠ j.val := fun e => here (UScalar.eq_of_val_eq e.symm)
          cases rest.revoked j (by omega) h' with
          | empty b a => exact .empty ((others j here).symm.trans b) a
          | socket b call a => exact .socket ((others j here).symm.trans b) call a
  obtain rfl := Library.ok_inj ran
  exact ⟨count, rows, counted, rfl, scan _ _ _ _ rfl run⟩

theorem socketSet_permit_ipv4_bootstrap_call {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (rowsOf udp)) {before after : Sockets}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.BootstrapError}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    UdpPermitCall udp before handle answer after := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .invalidHandle named
  | Ok slot =>
    obtain ⟨⟨answer', u'⟩, layer, ran⟩ := Library.bind_ok_inv ran
    have no : ∀ {why}, UdpPermitRefused (memOf udp) before.udp.udp slot why →
        (core.result.Result.Err why, before.udp.udp) = (answer', u') →
        UdpPermitCall udp before handle answer after := by
      intro why reason same_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact .refused named reason
    unfold Udp.permit_bootstrap at layer
    obtain ⟨on, mode, layer⟩ := Library.bind_ok_inv layer
    cases on with
    | false => exact no (.notAcquiring mode) (Library.ok_inj layer)
    | true =>
    simp only [↓reduceIte] at layer
    obtain ⟨o, read, layer⟩ := Library.bind_ok_inv layer
    cases o with
    | none => exact no (.noRow mode read) (Library.ok_inj layer)
    | some row =>
    obtain ⟨held, heldIs, layer⟩ := Library.bind_ok_inv layer
    split at layer
    · rename_i port; exact no (.unbound mode read port) (Library.ok_inj layer)
    rename_i port
    split at layer
    · rename_i named_
      refine no (.addressed mode read port ?_) (Library.ok_inj layer)
      rintro ⟨a, b⟩
      simp [a, b, core.option.Option.is_some] at named_
    rename_i every
    have every' : row.address = none ∧ row.remote = none := by
      cases a : row.address <;> cases b : row.remote <;> simp [a, b, core.option.Option.is_some] at every ⊢
    obtain ⟨shared, scan, layer⟩ := Library.bind_ok_inv layer
    cases shared with
    | true =>
      obtain ⟨j, other, apart, there, same_⟩ := udpPortShared_true scan
      exact no (.shared mode read port every' apart there same_) (Library.ok_inj layer)
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at layer
    have may : UdpMayPermit (memOf udp) before.udp.udp slot row := by
      refine ⟨mode, read, port, every', fun j other there apart => ?_⟩
      have counted : ∃ n, (rowsOf udp).count before.udp.udp.rows = ok n := by
        unfold Udp.port_shared at scan
        obtain ⟨n, h, _⟩ := Library.bind_ok_inv scan
        exact ⟨n, h⟩
      obtain ⟨n, counted⟩ := counted
      obtain ⟨b, scan', alone⟩ := port_shared_spec (memOf udp)
        (UdpLayerRfc.RowsLaw.of_chain _ ⟨laws.1, laws.2.1⟩) before.udp.udp slot row.port n counted
      obtain rfl := Library.ok_inj (scan.symm.trans scan')
      have inside : j.val < n.val := by
        by_contra past
        cases Library.ok_inj (there.symm.trans (laws.2.2.1 _ _ _ counted (Nat.le_of_not_lt past)))
      exact alone rfl j inside other there apart
    obtain ⟨u₁, revoked, layer⟩ := Library.bind_ok_inv layer
    obtain ⟨o₁, back, read₁, mut₁⟩ := laws.1 u₁.rows slot
    rw [mut₁, Std.bind_ok] at layer
    cases boot : row.bootstrap with
    | Acquiring =>
      obtain rfl : held = true := by rw [boot] at heldIs; exact (Library.ok_inj heldIs).symm
      obtain rfl := Library.ok_inj revoked
      obtain rfl := Library.ok_inj (read.symm.trans read₁)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj layer)
      obtain ⟨gen, set_, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      have self : ({ row with bootstrap := .Acquiring } : Socket U P) = row := by rw [← boot]
      refine .again named may boot ?_ set_ rfl
      simp only [self]
      exact udpSplitRowsSame_of_back laws mut₁
    | Off =>
      obtain rfl : held = false := by rw [boot] at heldIs; exact (Library.ok_inj heldIs).symm
      obtain ⟨n, rows, counted, rfl, out⟩ := udpRevokeEnded_rows laws revoked
      have inside : slot.val < n.val := by
        by_contra past
        cases Library.ok_inj (read.symm.trans (laws.2.2.1 _ _ _ counted (Nat.le_of_not_lt past)))
      cases out.revoked slot (Nat.zero_le _) inside with
      | empty b _ => cases Library.ok_inj (read.symm.trans b)
      | socket b call a =>
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans b))
        obtain rfl := Library.ok_inj (a.symm.trans read₁)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj layer)
        obtain ⟨gen, set_, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact .fresh named may boot counted out (udpSplitRowWritten_of_back laws mut₁ _) set_ rfl

/-- Every row after a new permission: its entries on the port revoked, no octet
changed, and the permission on this row alone. -/
theorem udpRowsRechecked_of_fresh {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) {before revoked after : Rows} {slot n : Usize} {row : Socket U P}
    {tx : Queue U P} (count : (rowsOf udp).count before = ok n)
    (revoke : RevokeRowsOut (memOf udp) row.port n 0#usize before revoked)
    (rows : UdpSplitRowWritten udp revoked after slot { row with tx := tx }
      { row with tx := tx, bootstrap := .Acquiring }) :
    UdpRowsRechecked (memOf udp) (revokeMeta row.port) before after ∧
      (∀ i old new, (rowsOf udp).row before i = ok (some old) → (rowsOf udp).row after i = ok (some new) →
        new.bootstrap = if i = slot then .Acquiring else old.bootstrap) := by
  have laws := storage.rows
  have each : ∀ i old, (rowsOf udp).row before i = ok (some old) → ∃ new,
      (rowsOf udp).row after i = ok (some new) ∧ new = { old with bootstrap := new.bootstrap, tx := new.tx } ∧
      (new.bootstrap = if i = slot then .Acquiring else old.bootstrap) ∧
      SameSizes (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        old.tx new.tx ∧ ∀ es met pay, UdpTxView (memOf udp) old.tx es met pay →
        ∃ met', UdpTxView (memOf udp) new.tx (es.map (revokeMeta row.port)) met' pay := by
    intro i old read
    have inside : i.val < n.val := by
      by_contra past
      cases Library.ok_inj (read.symm.trans (laws.2.2.1 _ _ _ count (Nat.le_of_not_lt past)))
    cases revoke.revoked i (Nat.zero_le _) inside with
    | empty b _ => cases Library.ok_inj (read.symm.trans b)
    | @socket old' q b call a =>
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans b))
      have views : ∀ es met pay, UdpTxView (memOf udp) old.tx es met pay →
          ∃ met', UdpTxView (memOf udp) q (es.map (revokeMeta row.port)) met' pay := by
        intro es met pay v
        obtain ⟨q', met', out⟩ := revoke_view (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
          (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst (UdpLayerRfc.Lawful.of_chain storage.metas) v row.port
        obtain rfl := Library.ok_inj (call.symm.trans out.call)
        exact ⟨met', out.view⟩
      have size := (UdpLayerTop.UdpTxAged.revoked call).sizes (.of_chain storage.metas) (.of_chain storage.payload)
      by_cases here : i = slot
      · subst here
        have same_ := Option.some.inj (Library.ok_inj (a.symm.trans rows.read))
        refine ⟨_, rows.wrote, ?_, by simp, ?_⟩
        · have := congrArg (fun s : Socket U P => { s with bootstrap := .Acquiring }) same_
          exact this.symm.trans (by rw [show q = tx from congrArg Socket.tx same_])
        · have tx_ : q = tx := congrArg Socket.tx same_
          rw [← tx_]; exact ⟨size, views⟩
      · exact ⟨_, (rows.other i here).trans a, rfl, by simp [here], size, views⟩
  refine ⟨⟨rows.count.trans revoke.count, fun i h => ?_, fun i old read => ?_, fun i old new read now => ?_⟩,
    fun i old new read now => ?_⟩
  · by_cases inside : i.val < n.val
    · cases revoke.revoked i (Nat.zero_le _) inside with
      | empty _ a =>
        have apart : i ≠ slot := fun e => by subst e; cases Library.ok_inj (a.symm.trans rows.read)
        exact (rows.other i apart).trans a
      | socket b _ _ => cases Library.ok_inj (h.symm.trans b)
    · exact laws.2.2.1 _ _ _ ((rows.count.trans revoke.count).trans count) (Nat.le_of_not_lt inside)
  · obtain ⟨new, a, b, _, _, c⟩ := each i old read
    exact ⟨new, a, b, c⟩
  · obtain ⟨_, a, _, _, size, _⟩ := each i old read
    cases Library.ok_inj (a.symm.trans now)
    exact size
  · obtain ⟨new', a, _, b, _⟩ := each i old read
    obtain rfl := Option.some.inj (Library.ok_inj (a.symm.trans now))
    exact b

end StackGlue.Poll
