import FictionetLayerTcp
import StorageLaws
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Open.Helpers
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard

/-! # A passive OPEN on a CLOSED reusable row is accepted

Several passive OPENs may listen on one port and address (#307):
`Tcp.host_open_passive` on a row in CLOSED that the host may reuse answers
a name, whatever the other rows hold. It reads no other row
(`TcpLayerHostOpenPassive.Opened`); the reset the row still owes, if any,
goes into the owed ring first, which has room (`row_reusable`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTier1

variable {M Bf Rn Rw Ow : Type}

theorem host_open_passive_named (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (atIdx : Usize) (port : U16)
    (tbound : fictionet_interface_streams.tcp.TcpBound) (c : conn.Conn Bf Rn)
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows atIdx = ok (some c))
    (closed : c.incarnation.state = .Closed)
    (reusable : Tcp.row_reusable mem s atIdx = ok true)
    (ring : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places →
      s.owed_start.val < places.length ∧ places.length ≤ Usize.max / 2) :
    ∃ g s', Tcp.host_open_passive mem s atIdx port tbound =
        ok (.Named { row := atIdx, generation := g }, s') ∧
      g.val = s.generation.val + 1 := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have view := (owedLaw laws).as_ref s.owed
  obtain ⟨startLt, capOk⟩ := ring _ view
  -- What `row_reusable` answering `true` says of the row and the host.
  obtain ⟨reuse, reuseRun, reuseIff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s atIdx
  rw [reusable] at reuseRun
  obtain rfl := TcpLayerScoreboard.ok_inj reuseRun
  obtain ⟨c', slot', notMax, -, room⟩ := reuseIff.mp rfl
  rw [slot] at slot'
  obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj slot')
  have noRefusal : user.Conn.open_passive_refusal c = ok none := by
    rw [TcpLayerHostOpenPassive.open_passive_refusal_eq, closed]
  -- The flush leaves the row CLOSED in its slot and the generation as it was.
  obtain ⟨o, back, read, slotMut⟩ := hRows.1 s.rows atIdx
  rw [slot] at read
  obtain rfl := TcpLayerScoreboard.ok_inj read
  obtain ⟨s1, c1, flush, slot1Read, c1Closed, sameGen⟩ :
      ∃ s1 c1, Tcp.flush_row_reset mem s atIdx = ok s1 ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows atIdx = ok (some c1) ∧
        c1.incarnation.state = .Closed ∧ s1.generation = s.generation := by
    cases hr : c.reset with
    | None =>
      refine ⟨{ s with rows := back (some c) }, c,
        (TcpLayerFlushRowReset.flush_row_reset_effect mem s atIdx _).mpr (.quiet slotMut hr),
        ?_, closed, rfl⟩
      show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some c)) atIdx =
        ok (some c)
      rw [((hRows.2.1 s.rows atIdx c back slotMut c).2 atIdx)]
      simp
    | Owed ends seq tos hop tsP tsV tsE =>
      have hlen : s.owed_len.val < ((owedLaw laws).view s.owed).length :=
        room (by rw [hr]; intro e; cases e)
      obtain ⟨s1, owe, sameRows, -⟩ := TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws
        { s with rows := back (some (TcpLayerFlushRowReset.flushed c)) }
        (Nat.lt_of_le_of_lt (Nat.zero_le _) startLt) capOk startLt hlen ends (.Reset seq) tos hop
        tsP tsV tsE
      refine ⟨s1, TcpLayerFlushRowReset.flushed c,
        (TcpLayerFlushRowReset.flush_row_reset_effect mem s atIdx _).mpr (.owed slotMut hr owe),
        ?_, closed, TcpLayerGeneration.owe_with_ts_generation
          (s := { s with rows := back (some (TcpLayerFlushRowReset.flushed c)) }) owe⟩
      rw [sameRows]
      show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        (back (some (TcpLayerFlushRowReset.flushed c))) atIdx =
          ok (some (TcpLayerFlushRowReset.flushed c))
      rw [((hRows.2.1 s.rows atIdx c back slotMut _).2 atIdx)]
      simp
  -- The next generation, the slot written back, and the row's own OPEN.
  obtain ⟨g, next, gVal⟩ := TcpLayerTopHandshakeOpen.next_generation_spec (g := s1.generation)
    (by rw [sameGen]; exact notMax)
  obtain ⟨o1, back1, read1, slot1⟩ := hRows.1 s1.rows atIdx
  rw [slot1Read] at read1
  obtain rfl := TcpLayerScoreboard.ok_inj read1
  obtain ⟨b, readBound⟩ := TcpLayerHostOpenPassive.bound_of_ok tbound
  obtain ⟨r, c2, run, initialized, -, -⟩ :=
    TcpLayerTopHandshakeConnSpecs.open_passive_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 port b g
  rw [(initialized c1Closed).result] at run
  refine ⟨g, _, (TcpLayerHostOpenPassive.host_open_passive_effect mem s atIdx port tbound _ _).mpr
    (.opened slot noRefusal reusable flush next slot1 readBound run), by rw [gVal, sameGen]⟩

#print axioms host_open_passive_named

end TcpLayerTier1
