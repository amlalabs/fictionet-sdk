import TcpLayer.Effect.Tcp.SettleTakenSyn
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Tick.Frame

/-! # A row that took a SYN gets its initial sequence number

`accepted_waits`: what `accept_syn` leaves. `Numbered s s' i row seated`: the host `s'` is `s` with the
number of the SYN owed by `row`, at slot `i`, chosen. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame (SlotUpdate)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerSynNumbered

/-- A row that took a SYN owes a SYN,ACK whose number is still to be chosen. -/
theorem accepted_waits {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful bR bM) {c row : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack seg ends now mtu = ok row) :
    TcpEffect.synUnsent row = true ∧ row.owes = true ∧ row.now = now := by
  obtain ⟨_, ran, state, _, _, _, atNow, owes, _, _, _, due, _, _, iss, _, _, max, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec bR bM eR eM lw c mss ws sack seg ends now mtu
  obtain rfl := ok_inj (run.symm.trans ran)
  exact ⟨(TcpEffect.synUnsent_true _).mpr ⟨due, .inr state, max.trans iss.symm⟩, owes, atNow⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `s'` is `s` after the SYN that `row`, at slot `i`, owes got its number. -/
structure Numbered (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow) (i : Usize)
    (row seated : conn.Conn Bf Rn) : Prop where
  slot : SlotSome mem s i row
  unsent : TcpEffect.synUnsent row = true
  owes : row.owes = true
  atClock : row.now = s.clock
  run : seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.clock =
      ok seated
  update : SlotUpdate mem s s' i seated
  reports : s'.reports_owed = s.reports_owed
  advice : s'.advice_owed = s.advice_owed

/-- The number is chosen before the row is written back. -/
theorem numbered_back (laws : TcpStorageLaws mem) {t : Tcp M Bf Rn Rw Ow} {i : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (slot : SlotSome mem t i old)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t.rows i = ok (some old, back))
    (waits : TcpEffect.synUnsent row = true ∧ row.owes = true ∧ row.now = t.clock) :
    ∃ seated, seated.reports = row.reports ∧
      Numbered mem { t with rows := back (some row) } { t with rows := back (some seated) } i row seated := by
  have wrote (new : conn.Conn Bf Rn) : SlotUpdate mem t { t with rows := back (some new) } i new :=
    have ⟨count, read⟩ := laws.rows.2.1 t.rows i old back mutable new
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl
      deferred_mask := rfl, deferred_at := rfl, count
      other := fun j elsewhere => (read j).trans (ite_eq_right elsewhere)
      at_row := (read i).trans (ite_eq_left rfl) }
  obtain ⟨_, _, seated, run, _, _, _, _, _, shape⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec _ _ _ _ row t.key t.micros t.clock
  exact ⟨seated, by rw [shape],
    { slot := (TcpLayerTopTimersTickFrame.slot_cases (wrote row) slot i row).mpr (.inl ⟨rfl, rfl⟩)
      unsent := waits.1, owes := waits.2.1, atClock := waits.2.2, run
      update := (wrote row).replaced (wrote seated), reports := rfl, advice := rfl }⟩

/-- A listener that took a SYN with nothing handed over: what settling it gives. -/
theorem numbered_accepted (laws : TcpStorageLaws mem) {t : Tcp M Bf Rn Rw Ow} {i : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {now : U64} (slot : SlotSome mem t i old)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t.rows i = ok (some old, back))
    (waits : TcpEffect.synUnsent row = true ∧ row.owes = true ∧ row.now = now) (clock : t.clock = now) :
    ∃ seated, settle_taken_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row .Listen none t.key
        t.micros now = ok seated ∧
      seated.reports = row.reports ∧
      Numbered mem { t with rows := back (some row) } { t with rows := back (some seated) } i row seated := by
  subst clock
  obtain ⟨seated, reports, numbered⟩ := numbered_back laws slot mutable waits
  exact ⟨seated, (TcpEffect.settle_taken_syn_listener waits.1).trans numbered.run, reports, numbered⟩

end TcpLayerSynNumbered
