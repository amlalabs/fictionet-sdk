import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapTable
import FictionetLayerUdp.Groups.Udp_boots
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Lemmas.Memory
import FictionetLayerUdp.Groups.Udp_prepare_unspecified
import FictionetLayerUdp.Groups.Udp_sendable_unspecified

/-! # Whether a datagram queued from 0.0.0.0 may go

The answer is read from the table when the datagram is at the front of its row: its
check, its remote, its size, and whether a row holds the permission on its port then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
private abbrev uRowsBh (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The row that holds the permission on `port`. -/
def UdpHolds (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (port : U16) (i : Usize) : Prop :=
  ∃ row, (uRowsBh mem).row u.rows i = ok (some row) ∧ row.port = port ∧ row.bootstrap = .Acquiring

/-- How far a queued datagram's permission has come. -/
inductive BootstrapUdpPhase where
  /-- Queued under the permission its port's row still has. -/
  | permitted
  /-- That permission has ended. The native check is the old one. -/
  | ended
  /-- A later permission was given on the port: the native check says so. -/
  | revoked

def BootstrapUdpTracked.InPhase (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (t : BootstrapUdpTracked) :
    BootstrapUdpPhase → Prop
  | .permitted => t.check = .Unspecified ∧ ∃ i, UdpHolds mem u t.occ.srcPort i
  | .ended => t.check = .Unspecified ∧ ∀ i, ¬ UdpHolds mem u t.occ.srcPort i
  | .revoked => t.check = .Revoked

/-- Native code would send it: the permission stands and it goes to 255.255.255.255. -/
def BootstrapUdpTracked.MayGo (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (t : BootstrapUdpTracked) :
    Prop :=
  t.InPhase mem u .permitted ∧ core.num.U32.from_be_bytes t.occ.remote = core.num.U32.MAX

theorem udpFindAcquiring_iff {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u : UdpState}
    {entries : List BootstrapUdpTracked} (laws : RowsLawful (uRowsBh mem))
    (table : BootstrapUdpTable mem n u entries) {port : U16} (nonzero : port ≠ 0#u16)
    (on : BootstrapMode.acquiring mem u.bootstrap = ok true) :
    ∃ found, Udp.find_acquiring mem u port = ok found ∧ ∀ i, found = some i ↔ UdpHolds mem u port i := by
  obtain ⟨allowed, mode⟩ : mem.BOOTSTRAP = ok .Acquiring ∧ u.bootstrap.mode = .Acquiring := by
    generalize is_ : true = out at on
    cases bootstrap_mode_acquiring_to_run on with
    | disabled _ => cases is_
    | enabled allowed =>
      refine ⟨allowed, ?_⟩
      cases m : u.bootstrap.mode <;> simp [m, isBootstrapAcquiring] at is_ ⊢
  obtain ⟨found, ran, some_iff, held⟩ := UdpLayerRfc.find_acquiring_spec mem .Acquiring u mode port n table.count
    (fun i => by obtain ⟨o, _, h, _⟩ := laws.1 u.rows i; exact ⟨o, h⟩)
  rw [UdpLayerMemory.with_boot mem allowed] at ran
  have holds : ∀ i, found = some i → UdpHolds mem u port i := by
    intro i is_
    obtain ⟨row, at_⟩ := held i is_
    exact ⟨row, at_.row, at_.port_eq, at_.acquiring⟩
  refine ⟨found, ran, fun i => ⟨holds i, ?_⟩⟩
  rintro ⟨row, read, port_, boot⟩
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.2.2.1 _ _ _ table.count (Nat.le_of_not_lt past)))
  have isSome : found.isSome = true := some_iff.mpr
    ⟨rfl, i, row, { below := inside, row := read, port_eq := port_, port_ne := nonzero, acquiring := boot }⟩
  obtain ⟨j, is_⟩ := Option.isSome_iff_exists.mp isSome
  obtain ⟨other, there, port', _⟩ := holds j is_
  rw [is_]
  by_contra apart
  exact table.alone i j row other read boot there (fun e => apart (by rw [e])) (port'.trans port_.symm)

theorem BootstrapUdpTracked.one_phase {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u : UdpState}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries) {t : BootstrapUdpTracked}
    (here : t ∈ entries) : ∃ phase, t.InPhase mem u phase ∧ ∀ other, t.InPhase mem u other → other = phase := by
  obtain ⟨row, read⟩ := table.present t here
  obtain ⟨es, met, pay, view⟩ := table.views _ row read
  obtain ⟨_, _, entry⟩ := table.tracked t here row es met pay read view
  rcases entry.checkOf with check | check
  · by_cases held : ∃ i, UdpHolds mem u t.occ.srcPort i
    · refine ⟨.permitted, ⟨check, held⟩, fun other h => ?_⟩
      cases other with
      | permitted => rfl
      | ended => obtain ⟨i, h'⟩ := held; exact (h.2 i h').elim
      | revoked => exact absurd (check.symm.trans h) (by simp)
    · refine ⟨.ended, ⟨check, fun i h => held ⟨i, h⟩⟩, fun other h => ?_⟩
      cases other with
      | permitted => exact (held h.2).elim
      | ended => rfl
      | revoked => exact absurd (check.symm.trans h) (by simp)
  · refine ⟨.revoked, check, fun other h => ?_⟩
    cases other with
    | permitted => exact absurd (check.symm.trans h.1) (by simp)
    | ended => exact absurd (check.symm.trans h.1) (by simp)
    | revoked => rfl

/-- The native decision, for the entry of any record. It is never the host's source
check. -/
theorem bootstrapUdp_sendable {mem : memory.Memory UM U P Rows Addr} (laws : RowsLawful (uRowsBh mem)) {n : Usize}
    {u : UdpState} {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries)
    {t : BootstrapUdpTracked} (here : t ∈ entries) {pay : List U8} {m : Meta}
    (entry : BootstrapUdpEntry t.occ t.check pay m) :
    unspecified_source mem m u.bootstrap = ok true ∧
      ∃ fits boots, fits_family m.remote m.len u.size4_max u.size6_max = ok fits ∧
        Udp.boots mem u m = ok boots ∧ (boots = true ↔ t.MayGo mem u) ∧
        Udp.sendable_unspecified mem u m = ok (boots && fits) := by
  have on := table.mode (.inl (List.ne_nil_of_mem here))
  obtain ⟨fits, size, _⟩ := UdpLayerRfc.fits_family_ok m.remote m.len u.size4_max u.size6_max
  have unspecified : unspecified_source mem m u.bootstrap = ok true := by
    unfold unspecified_source
    rw [entry.entryEq]
    rcases entry.checkOf with check | check <;> simp [check, on]
  obtain ⟨boots, ran, iff_⟩ : ∃ boots, Udp.boots mem u m = ok boots ∧ (boots = true ↔ t.MayGo mem u) := by
    unfold Udp.boots
    rw [unspecified, Std.bind_ok, entry.entryEq]
    rcases entry.checkOf with check | check
    · have zero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
      have send : bootstrap_send .Acquiring m.local m.remote =
          ok (decide (core.num.U32.from_be_bytes t.occ.remote = core.num.U32.MAX)) := by
        rw [entry.localEq, entry.remoteEq]
        simp [UdpLayerRfc.bootstrap_send_eq, UdpLayerRfc.bootSendOf, bootstrapUdpZero, zero]
      simp only [check, ↓reduceIte, send, Std.bind_ok, decide_eq_true_eq]
      obtain ⟨found, find, holder⟩ := udpFindAcquiring_iff laws table t.occ.srcPortNz on
      split
      · rename_i all
        rw [find, Std.bind_ok]
        refine ⟨_, rfl, ?_⟩
        have is_ : core.option.Option.is_some found = true ↔ ∃ i, UdpHolds mem u t.occ.srcPort i := by
          cases found with
          | none => simp only [core.option.Option.is_some]; exact ⟨fun h => by simp at h, fun ⟨i, h⟩ => by cases (holder i).mpr h⟩
          | some i => simp only [core.option.Option.is_some]; exact ⟨fun _ => ⟨i, (holder i).mp rfl⟩, fun _ => by simp⟩
        exact is_.trans ⟨fun h => ⟨⟨check, h⟩, all⟩, fun h => h.1.2⟩
      · rename_i all
        exact ⟨false, rfl, ⟨fun h => (by cases h), fun h => (all h.2).elim⟩⟩
    · simp only [check, ↓reduceIte]
      refine ⟨false, rfl, ⟨fun h => (by cases h), fun h => ?_⟩⟩
      exact absurd (check.symm.trans h.1.1) (by simp)
  refine ⟨unspecified, fits, boots, size, ran, iff_, ?_⟩
  unfold Udp.sendable_unspecified
  rw [ran, Std.bind_ok]
  cases boots <;> simp [size]

/-- `prepare` of such a head: the SEND from 0.0.0.0, marked as part of address
acquisition, with the entry's own hop limit and DF mode; or nothing, and no row is
chosen. Neither changes a row. -/
theorem bootstrapUdp_prepare {mem : memory.Memory UM U P Rows Addr} (laws : RowsLawful (uRowsBh mem)) {n : Usize}
    {u u' : UdpState} {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable mem n u entries)
    {t : BootstrapUdpTracked} (here : t ∈ entries) {pay : List U8} {m : Meta}
    (entry : BootstrapUdpEntry t.occ t.check pay m)
    {header : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (ran : Udp.prepare_unspecified mem u t.occ.slot m = ok (header, u')) :
    (t.MayGo mem u ∧ fits_family m.remote m.len u.size4_max u.size6_max = ok true ∧
        u' = { u with chosen := t.occ.slot } ∧ ∃ h, header = some h ∧ h.len.val = 8 + m.len.val ∧
          h.least = 0#usize ∧ h.requested.source = bootstrapUdpZero ∧
          h.requested.destination = .V4 t.occ.remote ∧ h.requested.hop_limit = t.occ.hop ∧
          h.requested.df_mode = t.occ.df ∧ h.requested.initializing = true) ∨
      (¬ (t.MayGo mem u ∧ fits_family m.remote m.len u.size4_max u.size6_max = ok true) ∧
        header = none ∧ u' = { u with chosen := core.num.Usize.MAX }) := by
  obtain ⟨_, fits, boots, size, _, iff_, sendable⟩ := bootstrapUdp_sendable laws table here entry
  unfold Udp.prepare_unspecified at ran
  rw [sendable, Std.bind_ok] at ran
  cases both : boots && fits with
  | true =>
    obtain ⟨rfl, rfl⟩ : boots = true ∧ fits = true := by simpa using both
    simp only [Bool.and_self, ↓reduceIte] at ran
    obtain ⟨len, add, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨send, made, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    refine .inl ⟨iff_.mp rfl, size, rfl, _, rfl, ?_, rfl, ?_⟩
    · have value := UScalar.add_equiv HEADER m.len
      rw [add] at value
      have eight : HEADER.val = 8 := by simp [HEADER]
      rw [← eight]; exact value.2.1
    · unfold send_of at made
      rw [entry.entryEq] at made
      simp only at made
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      exact ⟨entry.localEq, entry.remoteEq, rfl, rfl, rfl⟩
  | false =>
    rw [both] at ran
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    refine .inr ⟨fun h => ?_, rfl, rfl⟩
    rw [iff_.mpr h.1, Library.ok_inj (size.symm.trans h.2)] at both
    cases both

/-- Where the same rows hold the permission on a record's port, its phase is the same. -/
theorem BootstrapUdpTracked.phase_same {mem : memory.Memory UM U P Rows Addr} {u u' : UdpState}
    {t : BootstrapUdpTracked} (same_ : ∀ i, UdpHolds mem u' t.occ.srcPort i ↔ UdpHolds mem u t.occ.srcPort i)
    (phase : BootstrapUdpPhase) : t.InPhase mem u' phase ↔ t.InPhase mem u phase := by
  cases phase with
  | permitted => exact and_congr_right fun _ => exists_congr same_
  | ended => exact and_congr_right fun _ => forall_congr' fun i => not_congr (same_ i)
  | revoked => exact Iff.rfl

/-- After the socket on a port ends its permission, what was queued under it is in
the phase `.ended`, at the same record. Records on other ports keep their phase. -/
theorem UdpEndCall.phases {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : Sockets}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.InvalidHandle} {n slot : Usize}
    {row : Socket U P} {entries : List BootstrapUdpTracked} (call : UdpEndCall udp before handle answer after)
    (table : BootstrapUdpTable (memOf udp) n before.udp.udp entries)
    (named : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
    (read : (rowsOf udp).row before.udp.udp.rows slot = ok (some row)) (held : row.bootstrap = .Acquiring) :
    ∀ t ∈ entries,
      (t.occ.srcPort = row.port → t.InPhase (memOf udp) before.udp.udp .permitted →
        t.InPhase (memOf udp) after.udp.udp .ended) ∧
      (t.occ.srcPort ≠ row.port → ∀ phase, t.InPhase (memOf udp) after.udp.udp phase ↔
        t.InPhase (memOf udp) before.udp.udp phase) := by
  cases call with
  | invalidHandle refused => cases Library.ok_inj (refused.symm.trans named)
  | noRow selected missing _ _ =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans named))
    cases Library.ok_inj (missing.symm.trans read)
  | @ended _ slot' _ row' selected rows _ _ =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans named))
    obtain rfl := Option.some.inj (Library.ok_inj (rows.read.symm.trans read))
    intro t _
    refine ⟨fun port was => ⟨was.1, ?_⟩, fun port phase => BootstrapUdpTracked.phase_same (fun i => ?_) phase⟩
    · rintro i ⟨r, now, same_, boot⟩
      by_cases at_ : i = slot'
      · rw [at_, rows.wrote] at now
        obtain rfl := Option.some.inj (Library.ok_inj now)
        cases boot
      · rw [rows.other i at_] at now
        exact table.alone _ i _ r read held now at_ (same_.trans port)
    · by_cases at_ : i = slot'
      · rw [at_]
        constructor
        · rintro ⟨r, now, same_, _⟩
          rw [rows.wrote] at now
          obtain rfl := Option.some.inj (Library.ok_inj now)
          exact (port same_.symm).elim
        · rintro ⟨r, now, same_, _⟩
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans now))
          exact (port same_.symm).elim
      · unfold UdpHolds
        rw [show (uRowsBh (memOf udp)).row after.udp.udp.rows i = _ from rows.other i at_]

/-- A new permission never takes up a datagram queued before it: each record on its
port is revoked, and the others keep their phase. -/
theorem bootstrapUdp_fresh_phases {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : Sockets}
    {handle : sockets.UdpHandle} {n slot : Usize} {row : Socket U P} {entries : List BootstrapUdpTracked}
    (storage : UdpStorageLaws (memOf udp)) (call : UdpPermitCall udp before handle (.Ok ()) after)
    (table : BootstrapUdpTable (memOf udp) n before.udp.udp entries)
    (named : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
    (read : (rowsOf udp).row before.udp.udp.rows slot = ok (some row)) (off : row.bootstrap = .Off) :
    ∀ t ∈ entries,
      (t.occ.srcPort = row.port → (t.permittedOn row.port).InPhase (memOf udp) after.udp.udp .revoked) ∧
      (t.occ.srcPort ≠ row.port → t.permittedOn row.port = t ∧
        ∀ phase, t.InPhase (memOf udp) after.udp.udp phase ↔ t.InPhase (memOf udp) before.udp.udp phase) := by
  cases call with
  | again named' may held _ _ _ =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named'.symm.trans named))
    obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans read))
    rw [held] at off; cases off
  | @fresh _ slot' n' row' revoked tx named' may _ count revoke rows _ _ =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named'.symm.trans named))
    obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans read))
    obtain ⟨kept, boots⟩ := udpRowsRechecked_of_fresh storage count revoke rows
    intro t here
    obtain ⟨own, readOwn⟩ := table.present t here
    obtain ⟨es, met, pay, view⟩ := table.views _ own readOwn
    obtain ⟨_, _, entry⟩ := table.tracked t here own es met pay readOwn view
    refine ⟨fun port => ?_, fun port => ⟨?_, BootstrapUdpTracked.phase_same fun i => ?_⟩⟩
    · show (t.permittedOn _).check = .Revoked
      unfold BootstrapUdpTracked.permittedOn
      rcases entry.checkOf with check | check <;> simp [check, port]
    · unfold BootstrapUdpTracked.permittedOn
      rcases entry.checkOf with check | check <;> simp [check, port]
    · constructor
      · rintro ⟨r, now, same_, boot⟩
        obtain ⟨old, was, is_, _⟩ := kept.back storage.rows now
        have port_ : old.port = r.port := by rw [is_]
        by_cases at_ : i = slot'
        · rw [at_] at was
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
          exact (port (same_.symm.trans port_.symm)).elim
        · rw [boots i old r was now, ite_eq_right at_] at boot
          exact ⟨old, was, port_.trans same_, boot⟩
      · rintro ⟨old, was, same_, boot⟩
        obtain ⟨new, now, is_, _⟩ := kept.row i old was
        refine ⟨new, now, by rw [is_]; exact same_, ?_⟩
        rw [boots i old new was now]
        split
        · rfl
        · exact boot

end StackGlue.Poll
