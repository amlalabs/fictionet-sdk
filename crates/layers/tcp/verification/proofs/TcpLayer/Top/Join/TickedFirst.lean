import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Tcp.TakeGeneral.OfRun
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Top.Join.RowsKept

/-! # The row that a segment comes to was ticked first

A take ticks the row that it finds. When the timers close that row, it looks again, and then only a listener is left; and
TIME-WAIT hands its place over to a listener. So a row in SYN-RECEIVED that takes a segment was ticked in the same call
(`TickedAt`), if one row at most holds the segment's connection. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTakeGeneral
open TcpLayerTickRowForTake (TickRun stateClosed tick_row_for_take_effect)
open TcpLayerTopHandshakeSpecs (MatchesPeerConn find_for_spec matches_peer_spec)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
  {i j : Usize} {now : U64} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}

variable (mem) in
/-- The row at `i` was ticked at `now` if it is in SYN-RECEIVED. -/
def TickedAt (host : Tcp M Bf Rn Rw Ow) (i : Usize) (now : U64) : Prop :=
  ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) → row.incarnation.state = .SynReceived →
    ∃ old, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst old now row

variable (mem) in
/-- `look` gives the place of the segment's connection. -/
structure Sole (host : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (look : Result (Option Usize)) : Prop where
  named : ∀ j row, SlotSome mem host j row → MatchesPeerConn row net sp dp → look = ok (some j)

variable (mem) in
/-- The host answers no SYN with a cookie, and `look` gives the place of the segment's connection. -/
structure Alone (host : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (look : Result (Option Usize)) : Prop extends Sole mem host net sp dp look where
  key : host.cookies = none

/-- What a place holds is what a call that may write it reads there. -/
theorem read_of_select (laws : TcpStorageLaws mem) {held : Option (conn.Conn Bf Rn)}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows i = ok (held, back)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i = ok held := by
  obtain ⟨_, _, seen, edit⟩ := laws.rows.1 before.rows i
  obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans select))
  exact seen

/-- The first row that the take finds. -/
theorem TickedAt.of_tick (laws : TcpStorageLaws mem) {closed : Bool}
    (run : Tcp.tick_row_for_take mem before i now = ok (closed, after)) : TickedAt mem after i now := by
  intro row read _
  cases (tick_row_for_take_effect mem before i now closed after).mp run with
  | vacant select =>
    rw [laws.keep_vacant_row before.rows i _ select, read_of_select laws select] at read
    cases Library.ok_inj read
  | @live _ next _ select tick =>
    have wrote := ((laws.rows.2.1 _ _ _ _ select next).2 i).trans (ite_eq_left rfl)
    exact ⟨_, Option.some.inj (Library.ok_inj (wrote.symm.trans read)) ▸ tick⟩

/-- The row that it finds after the timers closed the first. -/
theorem TickedAt.of_again (laws : TcpStorageLaws mem)
    (sole : Sole mem before net sp dp (ok (some i)))
    (run : Tcp.tick_row_for_take mem before i now = ok (true, after))
    (again : Tcp.find_for mem after net sp dp = ok (some j)) : TickedAt mem after j now := by
  intro row read taken
  obtain ⟨count, counted, -⟩ := Library.bind_ok_inv ((TcpEffect.Tcp.find_for_eq mem after net sp dp).symm.trans again)
  obtain ⟨_, found, finds, -⟩ := find_for_spec laws.rows after _ counted net sp dp
  obtain ⟨_, slot, matched⟩ := finds j (Library.ok_inj (found.symm.trans again))
  obtain rfl := SlotSome.unique (slotSome_of_read laws ⟨_, counted⟩ read) slot
  rcases matched with connection | ⟨⟨listens, -⟩, -⟩
  swap
  · cases taken.symm.trans listens
  generalize gone : true = closed at run
  cases (tick_row_for_take_effect mem before i now closed after).mp run with
  | vacant => cases gone
  | live select tick =>
    by_cases here : j = i
    · subst here
      obtain rfl := ((slot_write laws select rfl).2.1 row slot).1
      rw [taken] at gone
      cases gone
    · exact (here (Option.some.inj (Library.ok_inj
        (sole.named j row (((slot_write laws select rfl).1 j row here).mp slot) connection))).symm).elim

/-- What a listener-only lookup finds listens. -/
private theorem listens_of_find {row : conn.Conn Bf Rn}
    (find : Tcp.find_for_with true mem before net sp dp = ok (some j))
    (there : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows j = ok (some row)) :
    row.incarnation.state = .Listen := by
  obtain ⟨_, _, picks⟩ := (TcpLayerFindFor.find_for_listener_effect before net sp dp _).mp find
  cases picks with
  | connection _ never => exact never.elim
  | listener _ answers =>
    rcases answers with ⟨_, never⟩ | ⟨_, read, matched⟩
    · cases never
    · obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read))
      obtain ⟨_, again, -, listener⟩ := matches_peer_spec row net sp dp
      obtain rfl := Library.ok_inj (matched.symm.trans again)
      exact (listener.mp rfl).1

/-- The row that takes the place of one in TIME-WAIT. -/
theorem TickedAt.of_hand (laws : TcpStorageLaws mem) {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {mtu : U32} {offers : Bool} {handed : Option Usize} {floor : Option U64} (ticked : TickedAt mem before i now)
    (handoff : Tcp.time_wait_handoff mem before i net decoded.fields.source_port decoded.fields.destination_port seg
      decoded.options.mss mtu = ok (offers, handed))
    (hand : HandOff mem before i handed after floor) : TickedAt mem after (handoffSlot handed i) now := by
  cases hand with
  | none none_ => exact none_ ▸ ticked
  | vacant some_ select =>
    subst some_
    simp only [TcpEffect.time_wait_handoff_eq, read_of_select laws select, bind_ok] at handoff
    split at handoff <;> cases (Prod.mk.inj (Library.ok_inj handoff)).2
  | @live j old _ _ some_ select _ =>
    subst some_
    intro row read taken
    have seen := read_of_select laws select
    have waits : old.incarnation.state = .TimeWait := by
      by_contra other
      cases (Prod.mk.inj (Library.ok_inj (handoff.symm.trans
        (TcpEffect.time_wait_handoff_non_tw_eq mem before i net _ _ seg _ mtu old seen other)))).2
    obtain ⟨_, find, -⟩ := TcpEffect.time_wait_handoff_selected mem seen waits handoff
    have elsewhere : j ≠ i := fun here => nomatch waits.symm.trans (listens_of_find find (here ▸ seen))
    rw [show handoffSlot (some j) i = j from rfl, (laws.rows.2.1 _ _ _ _ select _).2 j, ite_eq_right elsewhere] at read
    exact nomatch taken.symm.trans (listens_of_find find read)

end TcpLayerTopJoin
