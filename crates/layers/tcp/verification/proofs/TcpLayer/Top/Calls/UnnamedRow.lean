import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Lemmas.Data.Recv.ReadableSpec
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.Calls.RowReads
import TcpLayer.Top.Join.Unopened

/-! # A place whose row no OPEN named, and the octets of a named one

`write_send_at` and `read_recv_at` name a place, not a connection. A row that no OPEN named has generation 0: it
refuses both, and may receive nothing (`row_may_recv`).

The read at a place is stated on a host with another device MTU: it does not read that number. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName TcpError)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}
  {slot : Usize} {row : conn.Conn Bf Rn} {mtu : U32} {now : U64}

/-- A row with no generation is CLOSED, has no octet unread, and has no end to tell but "no connection". -/
theorem unnamed_row (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row))
    (unnamed : row.generation = 0#u64) :
    row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize ∧
      readEnd row = some .ConnectionDoesNotExist := by
  have related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h := rel
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  have here := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
  have closed := (related.unopened slot row here unnamed).closed
  obtain ⟨nothing, noFin, noEnd⟩ := (rows.2.ends slot row here).fresh closed unnamed
  refine ⟨closed, nothing, ?_⟩
  unfold readEnd TcpEffect.receiveEnd
  rw [noFin, closed, noEnd]
  rfl

/-- A place whose row no OPEN named refuses a RECEIVE: there is no connection. -/
theorem read_recv_at_unnamed (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (unnamed : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row) →
      row.generation = 0#u64) {out filled : Slice U8} {answer : core.result.Result (Usize × Bool) TcpError}
    (ran : stream.Tcp.read_recv_at mem { s with device_mtu := mtu } now slot out = ok (answer, s', filled)) :
    answer = .Err .ConnectionDoesNotExist := by
  obtain ⟨found, back, read, place⟩ := laws.rows.1 s.rows slot
  by_cases gone : ∀ row, found = some row → row.orphaned = true
  · exact (Library.ok_pair_inj (ran.symm.trans
      (read_recv_at_absent (s := { s with device_mtu := mtu }) place gone out))).1
  · obtain ⟨row, gone⟩ := not_forall.mp gone
    obtain ⟨rfl, held⟩ := Classical.not_imp.mp gone
    obtain ⟨-, nothing, over⟩ := unnamed_row rel read (unnamed row read)
    have refused :=
      read_recv_at_nothing (s := { s with device_mtu := mtu }) (now := now) place
        (Bool.eq_false_iff.mpr held) nothing out
    rw [over] at refused
    exact (Library.ok_pair_inj (ran.symm.trans refused)).1

/-- A place whose row no OPEN named may receive nothing more. -/
theorem row_may_recv_unnamed (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (unnamed : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row) →
      row.generation = 0#u64) : stream.Tcp.row_may_recv mem s slot = ok false := by
  obtain ⟨found, _, read, _⟩ := laws.rows.1 s.rows slot
  cases found with
  | none => unfold stream.Tcp.row_may_recv; simp [read]
  | some row =>
    obtain ⟨closed, nothing, -⟩ := unnamed_row rel read (unnamed row read)
    rw [row_may_recv_some read, closed, nothing]
    rfl

/-- A place whose row no OPEN named takes no SEND. -/
theorem write_send_at_unnamed (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (unnamed : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row) →
      row.generation = 0#u64) {data : Slice U8} {count : Usize}
    (ran : stream.Tcp.write_send_at mem s now slot data = ok (.Ok count, s')) : False := by
  obtain ⟨found, back, read, place⟩ := laws.rows.1 s.rows slot
  cases found with
  | none => exact nomatch (Library.ok_pair_inj (ran.symm.trans (TcpEffect.write_send_at_vacant mem s _ _ data place))).1
  | some row =>
    cases held : row.orphaned with
    | true =>
      exact nomatch (Library.ok_pair_inj (ran.symm.trans
        (TcpEffect.write_send_at_released mem s _ _ data place held))).1
    | false =>
      have closed := (unnamed_row rel read (unnamed row read)).1
      obtain ⟨e, refusal⟩ : ∃ e, TcpEffect.sendRefusal row = some e := by
        unfold TcpEffect.sendRefusal
        rw [closed]
        cases row.incarnation.send.fin <;> exact ⟨_, rfl⟩
      obtain ⟨told, reads⟩ : ∃ told, tcp_error_of e = ok told := by
        rw [TcpEffect.tcp_error_of_eq]
        cases e <;> exact ⟨_, rfl⟩
      exact nomatch (Library.ok_pair_inj (ran.symm.trans
        (TcpEffect.write_send_at_refused mem s _ _ data place held refusal reads))).1

/-- The two runs of `Tcp::readable` on a row the name owns are the octets it holds unread. -/
theorem owned_runs (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : TcpEffect.ownsName row nm.generation) {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer = first.val ++ second.val ∧
      (first.val ++ second.val).length = row.recv_buffer.len.val := by
  obtain ⟨_, _, again, -, holds⟩ :=
    TcpLayerTopDataRecv.tcp_readable_spec mem laws s nm fun _ r => (row_wf_of_rel rel r).2.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (runs.symm.trans again)
  have octets := (holds row read).1 owned
  exact ⟨octets.symm, octets ▸ TcpLayerTopDataRecv.ringBytes_length _ _ (row_wf_of_rel rel read).2.1⟩

/-- The two runs of `Tcp::readable` are what the row the name owns holds unread. -/
theorem readable_unread (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (owns : RowOwnsName mem s nm)
    {first second : Slice U8} (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) ∧
      row.generation = nm.generation ∧
      TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer = first.val ++ second.val := by
  obtain ⟨-, row, read, owned⟩ := owns
  exact ⟨row, read, owned.1, (owned_runs rel read owned runs).1⟩

end TcpTop
