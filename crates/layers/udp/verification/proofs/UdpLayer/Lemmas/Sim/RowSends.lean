import UdpLayer.Inv.SocketWaits
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Sim.Sockets

/-! # A step on the sends of one socket

`sim_remove`: taking one datagram out of a send queue takes its send from the
sends taken and leaves the other rows alone (`ConsumedSend`).
`sim_keep`: a step that rewrites one socket and keeps its sends (`KeptSends`),
such as checking its sources again (`sim_check_source`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The step from `s` to `next` took the send `taken`, `place` places into the
queue of socket `at_`, out of the sends taken `q.sending`; `g` are the sends of
each row before it. The socket was `old` and is `new`. -/
structure ConsumedSend (c : Cfg) (s next : Udp X M P R AD) (q after : Udp.Host.Run) (history : List Up')
    (n : Usize) (g : Nat → List Udp.Host.Taken) (taken : Udp.Host.Taken) (at_ : Usize) (place : Nat)
    (old new : Socket M P) : Prop where
  /-- The socket is one of the first `n` rows. -/
  within : at_.val < n.val
  /-- The socket before. -/
  read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some old)
  /-- The rows after. -/
  rows : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j =
    if j = at_ then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j
  /-- The send was at that place. -/
  here : (g at_.val)[place]? = some taken
  /-- The other datagrams wait for what they waited for. -/
  waits : ∀ packets, SocketWaits mem old.tx packets → SocketWaits mem new.tx (packets.eraseIdx place)
  /-- It is gone from the sends taken. -/
  split : ∃ earlier later, q.sending = earlier ++ taken :: later ∧ after.sending = earlier ++ later
  /-- The sends of each row after. -/
  left : RowsWithSends mem c next after history n fun j => if j = at_.val then (g at_.val).eraseIdx place else g j

/-- The step from `s` to `next` rewrote socket `at_`, `old` before and `new`
after, and kept every send; `status` is what it did to the resolutions
recorded for the socket's datagrams. -/
structure KeptSends (c : Cfg) (s next : Udp X M P R AD) (q : Udp.Host.Run) (history : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken) (at_ : Usize) (old new : Socket M P)
    (status : List Udp.Host.PendingSend → List Udp.Host.PendingSend) : Prop where
  /-- The socket is one of the first `n` rows. -/
  within : at_.val < n.val
  /-- The socket before. -/
  read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some old)
  /-- The rows after. -/
  rows : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j =
    if j = at_ then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j
  /-- As many of its datagrams wait. -/
  waiting : new.waiting = old.waiting
  /-- What its datagrams wait for. -/
  waits : ∀ packets, SocketWaits mem old.tx packets → SocketWaits mem new.tx (status packets)
  /-- `Sim` still holds. -/
  sim : Sim mem c next q history n
  /-- Each row holds the same sends. -/
  sends : RowsWithSends mem c next q history n g

variable {mem}

/-- The socket a send was taken from may be rewritten afterwards, its sends kept. -/
theorem ConsumedSend.then_kept {c : Cfg} {s mid next : Udp X M P R AD} {q after : Udp.Host.Run} {history : List Up'}
    {n at_ : Usize} {g g' : Nat → List Udp.Host.Taken} {taken : Udp.Host.Taken} {place : Nat} {old new new' : Socket M P}
    (consumed : ConsumedSend mem c s mid q after history n g taken at_ place old new)
    (same_ : g' = fun j => if j = at_.val then (g at_.val).eraseIdx place else g j)
    (kept : KeptSends mem c mid next after history n g' at_ new new' id) :
    ConsumedSend mem c s next q after history n g taken at_ place old new' :=
  { consumed with
    rows := fun j => by
      rw [kept.rows, consumed.rows]
      split <;> rfl
    waits := fun packets waits => kept.waits _ (consumed.waits packets waits)
    left := same_ ▸ kept.sends }

/-- **Taking a datagram out of a send queue**: its send leaves the sends taken,
and `Sim` holds of the rest, whatever is owed to the application then. -/
theorem sim_remove (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (view : RowsWithSends mem c s q ups n g) {at_ before waiting : Usize} {sock : Socket M P}
    {back : Option (Socket M P) → R} {tx : Queue M P} {es es' : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8}
    (inside : at_.val < n.val) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
    (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sock, back))
    (v : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (here : before.val < es.length)
    (out : RemoveOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx es met pay before tx es' met' pay')
    (fewer : sock.waiting = 0#usize → waiting = 0#usize) (turn chosen : Usize) (error : Option Nr) (error_at : Usize)
    (sent : Nat) (errors : List StackBoundary.SendRefusal)
    (errs : errors = match error with | none => [] | some f => [ipSendRefusalOf f]) (owed : errors.length ≤ sent) :
    ∃ taken sending,
      let next : Udp X M P R AD := { s with rows := back (some { sock with tx, waiting }), turn, chosen, send_error := error
                                            send_error_at := error_at }
      let after : Udp.Host.Run := { q with host := { q.host with sent }, sending, errors }
      SendOf c pay.val es[before.val] taken ∧
      ConsumedSend mem c s next q after ups n g taken at_ before.val sock { sock with tx, waiting } ∧
      Sim mem c next after ups n := by
  obtain ⟨_, _, _, held⟩ := (view.1 at_ sock inside read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det v held.view
  have there : before.val < (g at_.val).length := held.sends.length_eq ▸ here
  obtain ⟨earlier, later, split, left⟩ := perm_flatMap_remove g n.val at_.val _ _ q.sending inside
    (List.getElem_cons_eraseIdx_perm there).symm view.2.2
  have keeps : SameButSends mem { sock with tx, waiting } sock :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, .of_reads v.hmeta v.hpay out.view.hmeta out.view.hpay out.places out.size⟩
  have sends := sends_write rows view inside read write keeps ⟨_, _, _, held.removed out⟩
    (fun taken mem_ => (view.1 at_ sock inside read).slot taken (List.mem_of_mem_eraseIdx mem_)) left
  refine ⟨(g at_.val)[before.val], earlier ++ later, held.sends.get here there, ?_,
    sim_sockets rows sim (SameSockets.write rows write keeps) sends (sim.waits.write rows read write fewer) errs owed⟩
  exact { within := inside, read, rows := (rows.law.write s.rows at_ sock back write _).rows
          here := List.getElem?_eq_getElem there, waits := fun _ w => w.removed v out
          split := ⟨earlier, later, split, rfl⟩, left := sends.congr rfl rfl fun _ => rfl }

/-- Rewriting one socket, the same but for its send queue, which holds the same
sends. -/
theorem sim_keep (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (view : RowsWithSends mem c s q ups n g) {at_ : Usize} {old new : Socket M P} {back : Option (Socket M P) → R}
    {status : List Udp.Host.PendingSend → List Udp.Host.PendingSend} (inside : at_.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some old))
    (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some old, back))
    (keeps : SameButSends mem new old)
    (tx : ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c
      new.tx (g at_.val) es met pay)
    (waiting : new.waiting = old.waiting)
    (waits : ∀ packets, SocketWaits mem old.tx packets → SocketWaits mem new.tx (status packets)) :
    KeptSends mem c s { s with rows := back (some new) } q ups n g at_ old new status := by
  have same_ : (fun i => if i = at_.val then g at_.val else g i) = g := funext fun i => by split <;> simp_all
  have sends := sends_write (left := g at_.val) (sending := q.sending) rows view inside read write keeps tx
    (view.1 at_ old inside read).slot (same_.symm ▸ view.2.2)
  rw [same_] at sends
  exact { within := inside, read, rows := (rows.law.write s.rows at_ old back write new).rows, waiting, waits, sends
          sim := sim_sockets rows sim (SameSockets.write rows write keeps) sends
            (sim.waits.write rows read write waiting.trans) sim.errs sim.sentBound }

/-- **Checking a socket's sources** (`Socket::check_source`) keeps `Sim`, each
row's sends, and what the socket's datagrams wait for. -/
theorem sim_check_source
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (view : RowsWithSends mem c s q ups n g) {at_ : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    (inside : at_.val < n.val) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
    (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sock, back)) :
    ∃ checked, Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock
        c.s4 c.s6 s.addresses = ok checked ∧
      KeptSends mem c s { s with rows := back (some checked) } q ups n g at_ sock checked id := by
  obtain ⟨checked, run, out⟩ := check_source_row _ mem.coreconvertAsMutSelf_MetaSliceMetaInst _
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM sim.config.cfg_ok sock (view.1 at_ sock inside read).tx mem.AddressListInst s.addresses
    sim.config.addresses c.s4 c.s6 rfl rfl
  exact ⟨checked, run, sim_keep rows sim view inside read write
    ⟨⟨out.port, out.bootstrap, out.address, out.remote⟩, out.rx, out.sizes⟩ out.tx out.waiting fun _ w => w.congr out.waits rfl⟩

end UdpLayerSim
