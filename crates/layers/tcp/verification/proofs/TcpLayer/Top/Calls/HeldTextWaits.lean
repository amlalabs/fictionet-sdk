import TcpLayer.Lemmas.NoHangs.Fixed.HeldTextWaits
import TcpLayer.Lemmas.NoHangs.Fixed.Silent
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.InPlace.HeldTextWaits
import TcpLayer.Top.Join.InPlace.Step
import TcpLayer.Top.Join.QuietStep

/-! # A poll that ends early starts the waits of the text it left

Text written since the last poll waits from the time of the next one. A poll that ends before every
connection was asked calls `Tcp::held_text_waits` for the rest. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- The call always answers, keeps who holds each row, and nothing crosses TCP's boundary. -/
theorem held_text_waits_step (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (now : U64) :
    let r := tcpForm config key cookieKey deviceMtu
    ∃ s' es, Tcp.held_text_waits mem s now = ok s' ∧ RowsKept mem s s' ∧
      TcpRel mem laws config key cookieKey deviceMtu s' (log ++ es) h ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  cases untimed : s.text_untimed with
  | false =>
    refine ⟨s, [], (TcpEffect.held_text_waits_effect mem).mpr (.timed untimed), .refl s, ?_, List.forall_mem_nil _, ?_⟩
    · rwa [List.append_nil]
    · rw [OnTime, List.append_nil]
      exact id
  | true =>
    have ⟨_, _, base, _⟩ := rel
    obtain ⟨s', run, kept, -⟩ := held_text_waits_plus now untimed base
    have host := TcpLayerNoHangs.held_text_waits_kept (scope := .still) laws run (Nat.zero_le _) (.refl _)
    obtain ⟨es, after, timed, onTime⟩ := OpenResolutionRelWithSettle.of_rows_step now rel (crossed := []) rfl nofun rfl
      (List.forall_mem_nil _) (host.stays id) (NumbersKept.of_kept host).settled
      (kept.taken (taken := 0))
      (held_text_waits_rows laws (R := fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
        (fun _ _ => rfl) (fun _ _ _ => heldRow_marker) run)
      fun lasting base names => by
        obtain ⟨_, again, _, after, timed, onTime⟩ := held_text_waits_plus now untimed base
        obtain rfl := Library.ok_inj (run.symm.trans again)
        exact ⟨_, after, timed, onTime,
          names.of_quiet lasting base.toRel.kept after.toRel.kept after.toRel.only_logged nofun kept.holders
            (names.opened.of_quiet base.toRel.kept after.toRel nofun timed)⟩
    exact ⟨s', es, run, kept, by simpa [TcpRel] using after, timed, onTime⟩

/-- So the relation goes on with the same history. -/
theorem held_text_waits_keeps_rel {s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (rel : ∃ log, TcpRel mem laws config key cookieKey deviceMtu s log h)
    (run : Tcp.held_text_waits mem s now = ok s') :
    ∃ log, TcpRel mem laws config key cookieKey deviceMtu s' log h := by
  obtain ⟨_, _, again, -, after, -⟩ := held_text_waits_step rel.choose_spec now
  obtain rfl := Library.ok_inj (again.symm.trans run)
  exact ⟨_, after⟩

end TcpTop
