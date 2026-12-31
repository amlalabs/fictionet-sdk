import UdpLayer.Top.EachSocket
import UdpLayer.Inv.Sim.Memory
import UdpLayer.Lemmas.Sim.Small

/-! # Steps that rewrite sockets and keep what they are bound to

A step that leaves each socket its port, permission, address, remote and
receive queue (`SameSockets`) keeps all `Sim` says of the ports. It proves
only what its send queues then hold (`sim_sockets`): `RowsWithSends` names the
sends of each row, and `sends_write` states them after one row is written. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The FIFO witness of the ordinary UDP simulation. An annotated call
history can supply this witness explicitly before a queue pop. -/
abbrev RowsWithSends (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run)
    (ups : List Up') (n : Usize) (g : Nat → List Udp.Host.Taken) : Prop :=
  (∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i sock (g i.val)) ∧
  (∀ i, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none →
    g i.val = [] ∧ handlePort ups i = nullPort) ∧
  ((List.range n.val).flatMap g).Perm q.sending

/-- `new` is `old` with at most its checks, its waits and its send queue
changed. -/
structure SameButSends (new old : Socket M P) : Prop extends SameSocket new old where
  /-- The receive queue is the same. -/
  rx : new.rx = old.rx
  /-- The send queue has the same size. -/
  sizes : UdpQueue.SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.tx new.tx

/-- Each of the first `n` rows of `after` holds a socket exactly where `table`
does, the same but for its sends. -/
abbrev SameSockets (table after : R) (n : Usize) : Prop := EachSocket mem (SameButSends mem) table after n

variable {mem}

theorem SameButSends.memory {new old : Socket M P} (h : SameButSends mem new old) : KeepsMemory mem old new where
  rx := h.rx ▸ .refl _
  tx := h.sizes
  port := h.port
  address := h.address
  remote := h.remote

/-- Writing one socket back, the same but for its sends. -/
theorem SameSockets.write (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {table : R} {n at_ : Usize} {old new : Socket M P}
    {put : Option (Socket M P) → R}
    (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table at_ = ok (some old, put)) (same_ : SameButSends mem new old) :
    SameSockets mem table (put (some new)) n :=
  EachSocket.write rows (fun sock => ⟨SameSocket.refl sock, rfl, .refl _⟩) edit same_

/-- The ports bound, when each socket is bound as it was. -/
theorem EachSocket.bound {table after : R} {n : Usize} (each : EachSocket mem SameSocket table after n)
    {p : Udp.Host.ReceivePort} : (∃ i s, BoundAt mem after n i s ∧ p = portOfSock s) ↔
      ∃ i s, BoundAt mem table n i s ∧ p = portOfSock s := by
  constructor
  · rintro ⟨i, new, bound, rfl⟩
    obtain ⟨old, was, keeps⟩ := each.back bound.lt bound.row
    exact ⟨i, old, ⟨bound.lt, was, keeps.port ▸ bound.bound⟩, keeps.portOfSock⟩
  · rintro ⟨i, old, bound, rfl⟩
    obtain ⟨new, is, keeps⟩ := each.forward bound.lt bound.row
    exact ⟨i, new, ⟨bound.lt, is, keeps.port ▸ bound.bound⟩, keeps.portOfSock.symm⟩

/-- No two of them overlap, when none did. -/
theorem EachSocket.apart {table after : R} {n : Usize} (each : EachSocket mem SameSocket table after n)
    (apart : ∀ (i j : Usize) si sj, i.val < n.val → j.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some si) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table j = ok (some sj) → si.port ≠ 0#u16 → sj.port ≠ 0#u16 →
      i ≠ j → ¬ (portOfSock si).Overlaps (portOfSock sj)) :
    ∀ (i j : Usize) si sj, i.val < n.val → j.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some si) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after j = ok (some sj) → si.port ≠ 0#u16 → sj.port ≠ 0#u16 →
      i ≠ j → ¬ (portOfSock si).Overlaps (portOfSock sj) := by
  intro i j si sj hi hj ri rj bi bj different
  obtain ⟨oldI, rowI, keepsI⟩ := each.back hi ri
  obtain ⟨oldJ, rowJ, keepsJ⟩ := each.back hj rj
  rw [keepsI.portOfSock, keepsJ.portOfSock]
  exact apart i j oldI oldJ hi hj rowI rowJ (keepsI.port ▸ bi) (keepsJ.port ▸ bj) different

/-- **A step that keeps what each socket is bound to** keeps `Sim` when its
send queues hold the sends still taken, the error slot reads as the errors
still owed, and with nothing deferred none waits. -/
theorem sim_sockets (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (sim : Sim mem c s q ups n) {after : R} {turn chosen error_at : Usize} {error : Option Nr} {deferred_at : U64}
    {sent : Nat} {errors : List StackBoundary.SendRefusal} {sending : List Udp.Host.Taken}
    {g : Nat → List Udp.Host.Taken} (same_ : SameSockets mem s.rows after n)
    (sends : RowsWithSends mem c { s with rows := after } { q with sending } ups n g)
    (waits : NoneWaits mem after deferred_at n)
    (errs : errors = match error with | none => [] | some f => [ipSendRefusalOf f]) (owed : errors.length ≤ sent) :
    Sim mem c
      { s with rows := after, turn, chosen, deferred_at, send_error := error, send_error_at := error_at }
      { q with host := { q.host with sent }, sending, errors } ups n := by
  have bindings : EachSocket mem SameSocket s.rows after n := same_.mono fun _ _ h => h.toSameSocket
  refine sim_frame sim [.rows, .turn, .chosen, .sendError, .sendErrorAt, .deferredAt] [.sent, .sending, .errors]
    (by sim_same) (by sim_kept) ?_
  sim_rest
  case count => exact same_.count.trans sim.count
  case sockets => exact sim.sockets.each rows ((same_.rows rows sim.count).mono fun _ _ h => h.memory)
  case ports => exact fun p => (sim.ports p).trans bindings.bound.symm
  case apart => exact bindings.apart sim.apart
  case errs => exact errs
  case sentBound => exact owed
  case rows =>
    obtain ⟨some_, none_, perm⟩ := sends
    exact ⟨g, fun i sock inside read => row_congr (some_ i sock inside read) rfl rfl, none_, perm⟩
  case boot => exact boot_congr sim.boot rfl (fun _ _ => bindings.forward) fun _ _ => bindings.back
  case waits => exact waits

/-- `Sim` of rows that hold the same sockets. -/
theorem Sim.same_rows {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {after : R}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = ok n)
    (same_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i) : Sim mem c { s with rows := after } q ups n := by
  obtain ⟨g, some_, none_, perm⟩ := sim.rows
  refine sim_frame sim [.rows] [] (by sim_same) (by sim_kept) ?_
  sim_rest
  case waits => exact sim.waits.congr fun i sock _ read => ⟨sock, (same_ i).symm.trans read, id⟩
  case count => exact count
  case sockets => exact sim.sockets.congr same_
  case ports => exact fun p => by rw [sim.ports p]; simp [BoundAt.rows_iff same_]
  case apart => simpa only [same_] using sim.apart
  case rows =>
    exact ⟨g, fun i sock inside read => some_ i sock inside ((same_ i).symm.trans read),
      fun i inside read => none_ i inside ((same_ i).symm.trans read), perm⟩
  case boot => exact boot_same sim.boot rfl same_

/-- A per-row reading of the sends taken holds of a reading with the same
held datagrams and sends taken, the handles naming the same ports. -/
theorem RowsWithSends.congr {c : Cfg} {s : Udp X M P R AD} {q q' : Udp.Host.Run}
    {ups ups' : List Up'} {n : Usize} {g : Nat → List Udp.Host.Taken}
    (rows : RowsWithSends mem c s q ups n g) (held : q'.host.held = q.host.held)
    (sending : q'.sending = q.sending) (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    RowsWithSends mem c s q' ups' n g := by
  obtain ⟨hg, hgn, hperm⟩ := rows
  refine ⟨fun i sk hi h => row_congr (hg i sk hi h) held (hu i), fun i hi h => ?_, by rw [sending]; exact hperm⟩
  obtain ⟨h1, h2⟩ := hgn i hi h
  exact ⟨h1, by rw [hu]; exact h2⟩

/-- A socket the same but for its sends, its queue holding `sends`. -/
theorem Row.sends {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {i : Usize} {old new : Socket M P}
    {before sends : List Udp.Host.Taken}
    (row : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i old before)
    (same_ : SameButSends mem new old)
    (tx : ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c new.tx sends es met pay)
    (slot : ∀ taken ∈ sends, taken.slot = i.val) :
    Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i new sends :=
  ⟨by rw [row.handle, same_.portOfSock, same_.port],
    RxQueue.socket row.rx same_.rx same_.port same_.address same_.remote, tx, slot⟩

/-- The sends of each row after a step that keeps what each send queue holds. -/
theorem EachSocket.sends {E : Socket M P → Socket M P → Prop} {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} {g : Nat → List Udp.Host.Taken} {after : R} (h : EachSocket mem E s.rows after n)
    (same_ : ∀ new old, E new old → SameButSends mem new old)
    (tx : ∀ new old sends, E new old →
      (∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c old.tx sends es met pay) →
      ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c new.tx sends es met pay)
    (view : RowsWithSends mem c s q ups n g) : RowsWithSends mem c { s with rows := after } q ups n g :=
  ⟨fun i _ inside read =>
      let ⟨old, was, edited⟩ := h.back inside read
      let row := view.1 i old inside was
      row.sends (same_ _ _ edited) (tx _ _ _ edited row.tx) row.slot,
    fun i inside empty => view.2.1 i inside (h.empty inside empty), view.2.2⟩

/-- The sends of each row after the socket at `at_` is replaced by one that holds
`left`. -/
theorem sends_replaced {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} {g : Nat → List Udp.Host.Taken} (view : RowsWithSends mem c s q ups n g)
    {at_ : Usize} {old new : Socket M P} {table : R} (inside : at_.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some old))
    (after : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i =
      if i = at_ then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i)
    (same_ : SameButSends mem new old) {left sending : List Udp.Host.Taken}
    (tx : ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c new.tx left es met pay)
    (slots : ∀ taken ∈ left, taken.slot = at_.val)
    (perm : ((List.range n.val).flatMap fun i => if i = at_.val then left else g i).Perm sending) :
    RowsWithSends mem c { s with rows := table } { q with sending } ups n
      (fun i => if i = at_.val then left else g i) := by
  obtain ⟨some_, none_, _⟩ := view
  have place {i : Usize} (other : i ≠ at_) : i.val ≠ at_.val := fun e => other (UScalar.eq_of_val_eq e)
  refine ⟨fun i sock within now => ?_, fun i within now => ?_, perm⟩
  · rw [after] at now
    by_cases selected : i = at_
    · subst i
      rw [ite_eq_left rfl] at now
      obtain rfl := Option.some.inj (Library.ok_inj now)
      simp only [↓reduceIte]
      exact row_congr ((some_ at_ old inside read).sends same_ tx slots) rfl rfl
    · rw [ite_eq_right selected] at now
      simp only [place selected, ↓reduceIte]
      exact row_congr (some_ i sock within now) rfl rfl
  · rw [after] at now
    by_cases selected : i = at_
    · rw [ite_eq_left selected] at now
      cases Library.ok_inj now
    · rw [ite_eq_right selected] at now
      simp only [place selected, ↓reduceIte]
      exact none_ i within now

/-- The sends of each row after `at_` is written with a socket that holds
`left`. -/
theorem sends_write (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} {g : Nat → List Udp.Host.Taken} (view : RowsWithSends mem c s q ups n g)
    {at_ : Usize} {old new : Socket M P} {put : Option (Socket M P) → R} (inside : at_.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some old)) (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some old, put))
    (same_ : SameButSends mem new old) {left sending : List Udp.Host.Taken}
    (tx : ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c new.tx left es met pay)
    (slots : ∀ taken ∈ left, taken.slot = at_.val)
    (perm : ((List.range n.val).flatMap fun i => if i = at_.val then left else g i).Perm sending) :
    RowsWithSends mem c { s with rows := put (some new) } { q with sending } ups n
      (fun i => if i = at_.val then left else g i) :=
  sends_replaced view inside read (rows.law.write s.rows at_ old put edit new).rows same_ tx slots perm

/-- With nothing deferred none waits, after a row is replaced by a socket none
of whose datagrams waits where none did. -/
theorem NoneWaits.replaced {table table' : R} {deferred : U64} {n at_ : Usize} {old new : Socket M P}
    (h : NoneWaits mem table deferred n) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table at_ = ok (some old))
    (after : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table' i =
      if i = at_ then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i)
    (keeps : old.waiting = 0#usize → new.waiting = 0#usize) : NoneWaits mem table' deferred n := by
  refine h.congr fun i sock _ now => ?_
  rw [after] at now
  by_cases selected : i = at_
  · subst i
    rw [ite_eq_left rfl] at now
    obtain rfl := Option.some.inj (Library.ok_inj now)
    exact ⟨old, read, keeps⟩
  · rw [ite_eq_right selected] at now
    exact ⟨sock, now, id⟩

theorem NoneWaits.write (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {table : R} {deferred : U64} {n at_ : Usize}
    {old new : Socket M P} {put : Option (Socket M P) → R} (h : NoneWaits mem table deferred n)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table at_ = ok (some old)) (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table at_ = ok (some old, put))
    (keeps : old.waiting = 0#usize → new.waiting = 0#usize) : NoneWaits mem (put (some new)) deferred n :=
  h.replaced read (rows.law.write table at_ old put edit new).rows keeps

end UdpLayerSim
