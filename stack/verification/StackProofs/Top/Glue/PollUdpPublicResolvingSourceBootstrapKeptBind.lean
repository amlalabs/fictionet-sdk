import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressCheck
import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative

/-! # The whole-table source check, and bind

Neither changes a record: a datagram queued from 0.0.0.0 keeps its check `.Unspecified`
or `.Revoked` whatever addresses the host has. A bind gives its row no permission, and
native code refuses it a holder's port. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
variable {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u u' : Udp UM U P Rows Addr} {entries : List BootstrapUdpTracked}

private abbrev uRowsBd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- One row checked against the host's addresses. -/
private theorem row_checked (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {ad : Addr} {a : AddressLists} (reads : ReadsAs mem.AddressListInst ad a) {s4 : U32}
    {s6 : U128} {i : Usize} {row new : Socket U P} {back : Option (Socket U P) → Rows}
    (access : (uRowsBd mem).row_mut u.rows i = ok (some row, back))
    (check : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst row
      s4 s6 ad = ok new) :
    BootstrapUdpTable mem n { u with rows := back (some new) } entries ∧
      UdpTxPlain mem { u with rows := back (some new) } := by
  obtain ⟨_, _, read, access'⟩ := storage.rows.1 u.rows i
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.symm.trans access')
  obtain ⟨settled, wait, _⟩ := udpRowSettled_of_check storage reads (table.views i row read)
    (fun es met pay v => table.families i row es met pay read v) check
  exact bootstrapUdp_row_settled storage.rows table plain access settled fun some_ => by rw [← wait]; exact some_

theorem bootstrapUdp_check_sources (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {a : AddressLists} (reads : ReadsAs mem.AddressListInst u.addresses a)
    (run : Udp.check_sources mem u = ok u') :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' ∧ u' = { u with rows := u'.rows, source4 := u'.source4 } := by
  have laws := storage.rows
  unfold Udp.check_sources at run
  obtain ⟨s4, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨rows, loop, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  have scan : ∀ (k : Nat) (at_ : Usize) (t t' : Rows), count.val - at_.val = k →
      Udp.check_sources_loop mem t s4 u.source6 u.addresses count at_ = ok t' →
      BootstrapUdpTable mem n { u with rows := t } entries → UdpTxPlain mem { u with rows := t } →
      BootstrapUdpTable mem n { u with rows := t' } entries ∧ UdpTxPlain mem { u with rows := t' } := by
    intro k
    induction k with
    | zero =>
      intro at_ t t' hk ran tb pl
      rw [Udp.check_sources_loop] at ran
      have past : ¬ at_ < count := by scalar_tac
      simp only [past, ↓reduceIte] at ran
      obtain rfl := Library.ok_inj ran
      exact ⟨tb, pl⟩
    | succ k ih =>
      intro at_ t t' hk ran tb pl
      rw [Udp.check_sources_loop] at ran
      have before_ : at_ < count := by scalar_tac
      simp only [before_, ↓reduceIte] at ran
      obtain ⟨next, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have value' : next.val = at_.val + 1 := by rw [value]; rfl
      obtain ⟨⟨o, back⟩, access, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      obtain ⟨t₁, step, ran⟩ := Library.bind_ok_inv ran
      rw [add, Std.bind_ok] at ran
      cases o with
      | none =>
        obtain rfl := Library.ok_inj step
        rw [laws.2.2.2 _ _ _ access] at ran
        exact ih next t t' (by omega) ran tb pl
      | some row =>
        obtain ⟨new, check, step⟩ := Library.bind_ok_inv step
        obtain rfl := Library.ok_inj step
        obtain ⟨tb', pl'⟩ := row_checked (u := { u with rows := t }) storage tb pl reads access check
        exact ih next _ t' (by omega) ran tb' pl'
  obtain ⟨table', plain'⟩ := scan _ _ _ _ rfl loop table plain
  obtain ⟨table₂, plain₂⟩ := bootstrapUdp_same laws table' plain' (u' := { u with rows := rows, source4 := s4 }) rfl rfl
  exact ⟨table₂, plain₂, rfl⟩

/-- Row `i`, which had no port, got the settings of `new`, with no permission, and its
send queue stayed. No holder has the new port. -/
private theorem row_rebound (laws : RowsLawful (uRowsBd mem)) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {i : Usize} {row new : Socket U P} {back : Option (Socket U P) → Rows}
    (access : (uRowsBd mem).row_mut u.rows i = ok (some row, back)) (tx : new.tx = row.tx)
    (wait : new.wait_v6 = row.wait_v6) (off : new.bootstrap = .Off)
    (checks : new.checked4 = .Unchecked ∧ new.checked6 = .Unchecked)
    (clear : ∀ j holder, (uRowsBd mem).row u.rows j = ok (some holder) → holder.bootstrap = .Acquiring →
      new.port ≠ holder.port) :
    BootstrapUdpTable mem n { u with rows := back (some new) } entries ∧
      UdpTxPlain mem { u with rows := back (some new) } := by
  obtain ⟨_, _, read, access'⟩ := laws.1 u.rows i
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.symm.trans access')
  obtain ⟨count, each⟩ := laws.2.1 _ _ row back access new
  have was : ∀ {j r}, (uRowsBd mem).row (back (some new)) j = ok (some r) →
      (j = i ∧ r = new) ∨ (j ≠ i ∧ (uRowsBd mem).row u.rows j = ok (some r)) := by
    intro j r h
    by_cases here : j = i
    · subst here
      exact .inl ⟨rfl, (Option.some.inj (Library.ok_inj (((each j).trans (ite_eq_left rfl)).symm.trans h))).symm⟩
    · exact .inr ⟨here, ((each j).trans (ite_eq_right here)).symm.trans h⟩
  have queue : ∀ {j r}, (uRowsBd mem).row (back (some new)) j = ok (some r) →
      ∃ old, (uRowsBd mem).row u.rows j = ok (some old) ∧ r.tx = old.tx ∧ r.wait_v6 = old.wait_v6 := by
    intro j r h
    rcases was h with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact ⟨row, read, tx, wait⟩
    · exact ⟨r, old, rfl, rfl⟩
  have holds : ∀ {j r}, (uRowsBd mem).row (back (some new)) j = ok (some r) → r.bootstrap = .Acquiring →
      j ≠ i ∧ (uRowsBd mem).row u.rows j = ok (some r) := by
    intro j r h held
    rcases was h with ⟨_, rfl⟩ | old
    · rw [off] at held; cases held
    · exact old
  refine ⟨⟨count.trans table.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, table.ordered⟩, ⟨?_, ?_, plain.mode⟩⟩
  · intro j r h
    obtain ⟨old, o, q, _⟩ := queue h
    rw [q]; exact table.views j old o
  · intro j r h
    rcases was h with ⟨_, rfl⟩ | ⟨_, old⟩
    · exact ⟨.inl checks.1, .inl checks.2⟩
    · exact table.checks j r old
  · intro j r es met pay h v
    obtain ⟨old, o, q, _⟩ := queue h
    rw [q] at v; exact table.families j old es met pay o v
  · exact fun j r h held => table.holder j r (holds h held).2 held
  · intro j k r other h held there apart
    obtain ⟨_, old⟩ := holds h held
    rcases was there with ⟨_, rfl⟩ | ⟨_, old'⟩
    · exact clear j r old held
    · exact table.alone j k r other old held old' apart
  · exact fun some_ => table.mode (some_.imp id fun ⟨j, r, h, held⟩ => ⟨j, r, (holds h held).2, held⟩)
  · intro t here
    obtain ⟨old, o⟩ := table.present t here
    by_cases at_ : t.occ.slot = i
    · exact ⟨new, (each _).trans (ite_eq_left at_)⟩
    · exact ⟨old, ((each _).trans (ite_eq_right at_)).trans o⟩
  · intro t here r es met pay h v
    obtain ⟨old, o, q, _⟩ := queue h
    rw [q] at v; exact table.tracked t here old es met pay o v
  · intro j r es met pay k m h v at_ is_
    obtain ⟨old, o, q, _⟩ := queue h
    rw [q] at v; exact table.complete j old es met pay k m o v at_ is_
  · intro j r es met pay h v
    obtain ⟨old, o, q, _⟩ := queue h
    rw [q] at v; exact plain.outbound j old es met pay o v
  · intro j r es met pay h v some_
    obtain ⟨old, o, q, w⟩ := queue h
    rw [q] at v; rw [w] at some_; exact plain.waits j old es met pay o v some_

/-- No holder has a port that native code found free for this request. -/
private theorem clear_of_free (laws : RowsLawful (uRowsBd mem)) (table : BootstrapUdpTable mem n u entries)
    {req : fictionet_interface_datagrams_with_ports.BindRequest} (free : Udp.port_overlaps mem u req = ok false) :
    ∀ j holder, (uRowsBd mem).row u.rows j = ok (some holder) → holder.bootstrap = .Acquiring →
      req.port ≠ holder.port := by
  intro j holder read held same_
  obtain ⟨port, address, remote⟩ := table.holder j holder read held
  have inside : j.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.2.2.1 _ _ _ table.count (Nat.le_of_not_lt past)))
  unfold Udp.port_overlaps at free
  rw [table.count, Std.bind_ok] at free
  obtain ⟨b, ran, iff_⟩ := port_overlaps_loop_spec (mem := mem) u.rows req n
    (fun i => by obtain ⟨o, _, h, _⟩ := laws.1 u.rows i; exact ⟨o, h⟩) _ 0#usize rfl (Nat.zero_le _)
  obtain rfl := Library.ok_inj (free.symm.trans ran)
  have no : ¬ ∃ j : Usize, (0#usize).val ≤ j.val ∧ j.val < n.val ∧ Clash (uRowsBd mem) u.rows req j :=
    fun h => by cases iff_.mpr h
  refine no ⟨j, Nat.zero_le _, inside, holder, read, port, ?_, ?_, ?_, ?_⟩
  · exact congrArg UScalar.val same_.symm
  · left; simp [portOfSock, address]
  · left; simp [portOfSock, remote, remoteOf]
  · left; simp [portOfSock, address, remote, remoteOf, Udp.Host.ReceivePort.family]

/-- The ephemeral port native code picks is one it found free. -/
private theorem ephemeral_free {address : Option addresses.Address} {remote : Option (addresses.Address × U16)}
    {rand : U32} {port : U16} (run : Udp.select_ephemeral mem u address remote rand = ok (some port)) :
    Udp.port_overlaps mem u { address := address, port := port, remote := remote } = ok false := by
  unfold Udp.select_ephemeral at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨first, _, run⟩ := Library.bind_ok_inv run
  have scan : ∀ (k : Nat) (remaining : U32) (p : U16), remaining.val = k →
      Udp.select_ephemeral_loop mem u address remote p remaining = ok (some port) →
      Udp.port_overlaps mem u { address := address, port := port, remote := remote } = ok false := by
    intro k
    induction k with
    | zero =>
      intro remaining p hk ran
      rw [Udp.select_ephemeral_loop, ite_eq_right (by scalar_tac)] at ran
      cases Library.ok_inj ran
    | succ k ih =>
      intro remaining p hk ran
      rw [Udp.select_ephemeral_loop, ite_eq_left (by scalar_tac)] at ran
      obtain ⟨b, overlaps, ran⟩ := Library.bind_ok_inv ran
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        obtain rfl := Option.some.inj (Library.ok_inj ran)
        exact overlaps
      | true =>
        simp only [↓reduceIte] at ran
        obtain ⟨p', _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨rest, less, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨rest', less', value⟩ := Library.ok_of_spec (U32.sub_spec (x := remaining) (y := 1#u32) (by scalar_tac))
        obtain rfl := Library.ok_inj (less'.symm.trans less)
        exact ih _ p' (by scalar_tac) ran
  exact scan _ _ _ rfl run

/-- A row with no port, bound by native code and then checked. -/
private theorem bind_row_kept (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {a : AddressLists} (reads : ReadsAs mem.AddressListInst u.addresses a) {i : Usize}
    {sock : Socket U P} (read : (uRowsBd mem).row u.rows i = ok (some sock)) (none_ : sock.port = 0#u16)
    {req : fictionet_interface_datagrams_with_ports.BindRequest} (free : Udp.port_overlaps mem u req = ok false)
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome} (run : BindRowRun mem u i req outcome u') :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' := by
  have laws := storage.rows
  cases run with
  | missing access =>
    exact bootstrapUdp_same laws table plain (laws.2.2.2 _ _ _ access) rfl
  | @wrote back row bound checked _ access bind check =>
    obtain ⟨_, _, read', access'⟩ := laws.1 u.rows i
    obtain ⟨same_, rfl⟩ := Library.ok_pair_inj (access.symm.trans access')
    obtain rfl := Option.some.inj (same_.trans (Library.ok_inj (read'.symm.trans read)))
    unfold Socket.bind at bind
    split at bind
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj bind
      exact row_checked storage table plain reads access check
    · simp only [socket_receive_port_eq, Std.bind_ok] at bind
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj bind
      obtain ⟨table₁, plain₁⟩ := row_rebound laws table plain access rfl rfl rfl ⟨rfl, rfl⟩
        (new := { row with
          port := req.port, address := req.address, checked4 := .Unchecked, checked6 := .Unchecked
          remote := req.remote, bootstrap := .Off }) (clear_of_free laws table free)
      obtain ⟨_, each⟩ := laws.2.1 _ _ row back access { row with
        port := req.port, address := req.address, checked4 := .Unchecked, checked6 := .Unchecked
        remote := req.remote, bootstrap := .Off }
      obtain ⟨o, back₁, read₁, access₁⟩ := laws.1 (back (some { row with
        port := req.port, address := req.address, checked4 := .Unchecked, checked6 := .Unchecked
        remote := req.remote, bootstrap := .Off })) i
      obtain rfl := Library.ok_inj (((each i).trans (ite_eq_left rfl)).symm.trans read₁)
      obtain ⟨table₂, plain₂⟩ := row_checked storage table₁ plain₁ reads access₁ check
      have count₁ := (laws.2.1 _ _ _ back₁ access₁ checked)
      have count₂ := (laws.2.1 _ _ row back access checked)
      have rowsSame : UdpRowsSettled mem (back₁ (some checked)) (back (some checked)) := by
        have all : ∀ j, (uRowsBd mem).row (back (some checked)) j = (uRowsBd mem).row (back₁ (some checked)) j := by
          intro j
          rw [count₂.2 j, count₁.2 j, each j]
          split <;> rfl
        refine ⟨count₂.1.trans ((laws.2.1 _ _ row back access _).1.symm.trans count₁.1.symm), fun j h => (all j).trans h,
          fun j old h => ⟨old, (all j).trans h, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met pay v =>
            ⟨es, met, v, udpMetas_settled_refl es⟩⟩⟩
      refine ⟨table₂.settled laws rowsSame rfl, plain₂.settled laws table₂.views rowsSame rfl
        fun j old new was now some_ => ?_⟩
      have eq : (uRowsBd mem).row (back (some checked)) j = (uRowsBd mem).row (back₁ (some checked)) j := by
        rw [count₂.2 j, count₁.2 j, each j]; split <;> rfl
      obtain rfl := Option.some.inj (Library.ok_inj ((eq.trans was).symm.trans now))
      exact .inl some_

theorem bootstrapUdp_bind_at (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {a : AddressLists} (reads : ReadsAs mem.AddressListInst u.addresses a) {i : Usize}
    {req : fictionet_interface_datagrams_with_ports.BindRequest}
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome} (run : Udp.bind_at mem u i req = ok (outcome, u')) :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' := by
  have laws := storage.rows
  cases (bind_at_effect mem _ _ _ _ _).mp run with
  | invalid | missing | occupied | inUse => exact ⟨table, plain⟩
  | noPort => exact bootstrapUdp_same laws table plain rfl rfl
  | named _ row free _ clear write => exact bind_row_kept storage table plain reads row free clear write
  | drawn _ row free _ _ select write =>
    obtain ⟨table₁, plain₁⟩ := bootstrapUdp_same laws table plain (u' := drewPort u) rfl rfl
    exact bind_row_kept (u := drewPort u) storage table₁ plain₁ reads row free (ephemeral_free select) write

/-- The public bind, whatever it answers. -/
theorem bootstrapUdp_bind {UE : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {before after : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (table : BootstrapUdpTable (udpMemOf udp) n before.udp entries) (plain : UdpTxPlain (udpMemOf udp) before.udp)
    {a : AddressLists} (reads : ReadsAs (udpMemOf udp).AddressListInst before.udp.addresses a)
    {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError}
    (run : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    BootstrapUdpTable (udpMemOf udp) n after.udp entries ∧ UdpTxPlain (udpMemOf udp) after.udp := by
  cases udpSockets_checked_bind_of_run run with
  | invalidHandle | missingRow | occupiedRow => exact ⟨table, plain⟩
  | checked slot row answer next _ _ _ ran => exact bootstrapUdp_bind_at storage table plain reads ran

end StackGlue.Poll
