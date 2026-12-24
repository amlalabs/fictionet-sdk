import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Sim
import TcpLayer.Effect.Tcp.ClearDeferredLoop
import FictionetLayerTcp.Groups.Tcp_maybe_clear_deferred

/-! # Clearing deferred rows on two tables that differ in one row's path MSS

`Tcp::clear_deferred_loop` walks the table and moves each deferred row to
the ordinary queue (`clearDeferredRow`), which reads the row's cold mask,
never its path MSS: on two such tables it leaves two such tables. By
induction on the loop's run (`clear_deferred_loop_effect`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem clearDeferredRow_setPath (pm : U64) (r : conn.Conn Bf Rn) :
    TcpEffect.clearDeferredRow (setPath pm r) = setPath pm (TcpEffect.clearDeferredRow r) := by
  by_cases h : (r.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8
  · simp only [TcpEffect.clearDeferredRow, setPath, setInc, setCold, h, ↓reduceIte]
    rfl
  · simp only [TcpEffect.clearDeferredRow, setPath, setInc, setCold, h, Bool.false_eq_true, ↓reduceIte]

theorem clear_deferred_loop_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (t t' : Rw) (count start : Usize) (h : RowsPath mem at_ pm t t') :
    RelOk (RowsPath mem at_ pm) (Tcp.clear_deferred_loop mem t count start)
      (Tcp.clear_deferred_loop mem t' count start) := by
  intro out hout
  have run := (TcpEffect.clear_deferred_loop_effect mem count start t out).mp hout
  suffices key : ∀ i acc r, Loop.LoopFold count (TcpEffect.ClearDeferredStep mem) i acc r →
      ∀ acc', RowsPath mem at_ pm acc acc' →
        ∃ r', Loop.LoopFold count (TcpEffect.ClearDeferredStep mem) i acc' r' ∧
          RowsPath mem at_ pm r r' by
    obtain ⟨r', hr', hrel⟩ := key _ _ _ run t' h
    exact ⟨r', (TcpEffect.clear_deferred_loop_effect mem count start t' r').mpr hr', hrel⟩
  intro i acc r hrun
  induction hrun with
  | done past => exact fun acc' h => ⟨acc', .done past, h⟩
  | step below st inc _ ih =>
    intro acc' h
    cases st with
    | @read slot back hread =>
      obtain ⟨⟨o', back'⟩, hm', hn, hs⟩ := rowMut_cases mem lawful h _ _ hread
      dsimp only at hn hs
      cases slot with
      | none =>
        obtain ⟨rfl, hr⟩ := hn rfl
        obtain ⟨r', hr', hrel⟩ := ih (back' none) hr
        exact ⟨r', .step below (.read hm') inc hr', hrel⟩
      | some row =>
        rcases hs row rfl with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
        · obtain ⟨r', hr', hrel⟩ := ih _ (hr (TcpEffect.clearDeferredRow row))
          refine ⟨r', .step below (.read hm') inc ?_, hrel⟩
          simpa only [Option.map_some, clearDeferredRow_setPath] using hr'
        · obtain ⟨r', hr', hrel⟩ := ih _ (hr (TcpEffect.clearDeferredRow row))
          exact ⟨r', .step below (.read hm') inc hr', hrel⟩

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_rel (clear_deferred_loop_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ _ _ ?_)
          (fun _ _ _ => ?_)); rows_close))

theorem clear_deferred_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (hP : RowsPath mem at_ pm s.rows t') :
    RelOk (HostPath mem at_ pm) (Tcp.clear_deferred mem s) (Tcp.clear_deferred mem { s with rows := t' }) := by
  unfold Tcp.clear_deferred
  rel_run mem at_ pm

theorem maybe_clear_deferred_rel
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} (s : Tcp M Bf Rn Rw Ow) (t' : Rw) (hP : RowsPath mem at_ pm s.rows t')
    (now : U64) :
    RelOk (HostPath mem at_ pm) (Tcp.maybe_clear_deferred mem s now)
      (Tcp.maybe_clear_deferred mem { s with rows := t' } now) := by
  unfold Tcp.maybe_clear_deferred
  refine relOk_ite (fun _ => clear_deferred_rel mem lawful s t' hP) (fun _ => relOk_ok ⟨rfl, hP⟩)

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_host $mm (maybe_clear_deferred_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ ?_ _)
          (fun _ _ _ => ?_)); rows_close))

macro_rules
  | `(tactic| rel_call $mm $ix $pm) => `(tactic|
      ((refine maybe_clear_deferred_rel (at_ := $ix) (pm := $pm) $mm ‹_› _ _ ?_ _); rows_close))

end TcpLayerPrepareFrame
