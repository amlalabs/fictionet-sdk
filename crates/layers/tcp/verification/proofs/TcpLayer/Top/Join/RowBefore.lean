import TcpLayer.Lemmas.Flow.RowFor
import TcpLayer.Lemmas.Handshake.Cookie.Path.ConfirmsCookie
import TcpLayer.Top.Join.RowTaken

/-! # The row of a connection before an acknowledgment that may confirm a cookie

`row_before`: the timers of the row run, and nothing else happens to it unless they close it: only a row in LISTEN
confirms a cookie. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerFlow (OneConnection)
open TcpLayerRowTimers (Timed ticked_leaves)
open TcpLayerTickRowForTake (TickRun)
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow}

/-- The row `row` at `i` before the segment, in the host `t`: `c` after its timers, which closed it, or else the host is
ready and `c` stands there. -/
def Before (mem : memory.Memory M Bf Rn Rw Ow) (t : Tcp M Bf Rn Rw Ow) (i : Usize) (row : conn.Conn Bf Rn) (ready : Bool) :
    Prop :=
  ∃ clock c, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row clock c ∧
    (c.incarnation.state = .Closed ∧ (∃ next, SlotSome mem t i next ∧ SameHolder c next) ∨
      c.incarnation.state ≠ .Closed ∧ ready = true ∧ SlotSome mem t i c ∧
        ∀ net sp dp, OneConnection mem t.rows net sp dp)

theorem row_before (laws : TcpStorageLaws mem) {now : U64} {endpoints : fictionet_interface_datagrams.DatagramEndpoints}
    {bytes : Slice U8} {ready : Bool} {source destination : U16} {i : Usize} {row : conn.Conn Bf Rn}
    (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) (asks : asks_to_open bytes = ok false)
    (long : TcpProtoSpec.fixedHeaderLen ≤ bytes.length) (ports : TcpEffect.portsOf bytes = ok (source, destination))
    (one : ∀ net sp dp, OneConnection mem s.rows net sp dp) (slot : SlotSome mem s i row)
    (matched : MatchesPeerConn row (TcpEffect.endpointsNetwork endpoints) source destination)
    (timed : Timed (bufLaw laws) row) (past : row.incarnation.state ≠ .Listen) :
    Before mem t i row ready := by
  obtain ⟨_, _, ends, clock, stepped, found, ended, ticked, looked, opens, ports', step, find, tick, again, opened, last⟩ :=
    TcpEffect.resets_before_answer_inv run
  cases Library.ok_inj (ports.symm.trans ports')
  -- The clock leaves the rows.
  have rows : stepped.rows = s.rows := by
    rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq] at step
    exact (Library.ok_pair_inj step).2 ▸ rfl
  have one : ∀ net sp dp, OneConnection mem stepped.rows net sp dp := rows ▸ one
  have slot : SlotSome mem stepped i row := by simpa only [SlotSome, rows] using slot
  obtain ⟨count, counted, -⟩ := id slot
  have named := TcpLayerFlow.find_for_of_matched laws.rows (one _ _ _) slot matched
  cases Library.ok_inj (find.symm.trans (TcpLayerFlow.rowFor_of_find_for laws.rows (one _ _ _) counted named))
  obtain ⟨c, there, ran, closed, others⟩ := slot_ticked laws slot tick
  refine ⟨clock, c, ran, ?_⟩
  by_cases gone : c.incarnation.state = .Closed
  · refine .inl ⟨gone, ?_⟩
    have kept : RowsKept mem ticked t := by
      cases opens with
      | false => exact (Library.ok_pair_inj last).2 ▸ RowsKept.refl _
      | true =>
        obtain ⟨-, rfl⟩ | ⟨-, _, _, flush⟩ := TcpEffect.clearPair_inv last
        · exact RowsKept.refl _
        · exact (ArriveSteps.kept (key := s.key) (micros := s.micros) (now := now)).flush_resets_first laws (RowsKept.refl _) flush
    obtain ⟨next, slot, held⟩ := kept.forth i c there
    exact ⟨next, slot, held⟩
  · obtain ⟨-, kept⟩ := (TcpLayerRowTimers.ticked (runsLaw laws) timed ran).resolve_left gone
    have ends_ : c.ends = row.ends := congrArg (·.1) (ticked_leaves ran).rest
    have stays : ended = false := by
      rw [closed]; unfold TcpLayerTickRowForTake.stateClosed
      cases is : c.incarnation.state <;> first | rfl | exact absurd is gone
    subst stays
    cases Library.ok_inj again
    -- The row is not in LISTEN and confirms nothing.
    obtain ⟨confirms, confirmed, listener⟩ := TcpLayerCookieConfirmTotal.confirms_cookie_spec (mem := mem) laws.rows ticked
      (some i) ends clock long
    have none_ : confirms = false := Bool.eq_false_iff.mpr fun yes => by
      obtain ⟨_, _, ⟨⟩, read, listens⟩ := listener yes
      obtain ⟨_, _, _, seen⟩ := id there
      cases Library.ok_inj (seen.symm.trans read)
      exact past (kept.state.symm.trans listens)
    simp only [TcpEffect.opensAt, asks, confirmed, none_, bind_ok, Bool.false_eq_true, ↓reduceIte] at opened
    cases Library.ok_inj opened
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj last
    refine .inr ⟨gone, rfl, there, fun net sp dp => (one net sp dp).of_rows fun j found read holds => ?_⟩
    have at_ : SlotSome mem ticked j found := slotSome_of_read laws (there.imp fun _ => And.left) read
    by_cases same : j = i
    · subst same
      obtain rfl := SlotSome.unique at_ there
      obtain ⟨_, _, _, read⟩ := slot
      exact ⟨row, read, holds.of_ends kept.state.symm ends_.symm⟩
    · obtain ⟨_, _, _, read⟩ := (others j found same).mp at_
      exact ⟨found, read, holds⟩

end TcpLayerTopJoin
